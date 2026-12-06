#!/usr/bin/env python3
"""Compute traces using the CM norm rule, then compare independently to PARI."""
import argparse
import csv
import gzip
import json
import math
import subprocess
from io import StringIO
from pathlib import Path


def primes_to(limit):
    sieve = bytearray([1]) * (limit + 1)
    sieve[:2] = b"\0\0"
    for p in range(2, math.isqrt(limit) + 1):
        if sieve[p]:
            count = (limit - p * p) // p + 1
            sieve[p * p : limit + 1 : p] = bytes(count)
    return [p for p in range(2, limit + 1) if sieve[p]]


def cm_traces(primes, limit):
    split = {p for p in primes if p % 3 == 1}
    trace = {}
    for b in range(1, math.isqrt(limit // 3) + 1):
        for a in range(1, math.isqrt(limit - 3 * b * b) + 1):
            p = a * a + 3 * b * b
            if p in split:
                signed_a = a if a % 3 == 1 else -a
                assert signed_a % 3 == 1
                value = 2 * signed_a
                assert p not in trace or trace[p] == value
                trace[p] = value
    assert set(trace) == split
    return {p: trace.get(p, 0) for p in primes}


def histogram(trace):
    split = [a / (2 * math.sqrt(p)) for p, a in trace.items() if p % 3 == 1]
    edges = [i / 5 for i in range(-5, 6)]
    counts = [0] * 10
    for value in split:
        counts[min(9, int(5 * (value + 1)))] += 1
    print(f"split_primes={len(split)}")
    print("left,right,count,cm_expected,semicircle_expected")

    def semicircle_cdf(x):
        return 0.5 + (math.asin(x) + x * math.sqrt(1 - x * x)) / math.pi

    for i, count in enumerate(counts):
        a, b = edges[i : i + 2]
        cm = (math.asin(b) - math.asin(a)) / math.pi
        st = semicircle_cdf(b) - semicircle_cdf(a)
        print(f"{a:.1f},{b:.1f},{count},{len(split)*cm:.2f},{len(split)*st:.2f}")


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--gp", default="gp")
    parser.add_argument("--lmfdb", type=Path)
    parser.add_argument("--lmfdb-qexp", type=Path)
    parser.add_argument("--output", type=Path, default=Path("ap.csv.gz"))
    args = parser.parse_args()
    limit = 10**6
    primes = primes_to(limit)
    trace = cm_traces(primes, limit)
    program = "E=ellinit([0,0,0,0,1]);forprime(p=2,10^6,print(p,\",\",ellap(E,p)));"
    run = subprocess.run([args.gp, "-fq"], input=program, capture_output=True,
                         text=True, check=True)
    assert not run.stderr, run.stderr
    pari = {int(p): int(a) for p, a in csv.reader(StringIO(run.stdout))}
    assert trace == pari
    print(f"PARI exact matches={len(pari)}")
    if args.lmfdb:
        expected = json.loads(args.lmfdb.read_text())["data"][0]["aplist"]
        assert [trace[p] for p in primes[:len(expected)]] == expected
        print(f"LMFDB exact matches={len(expected)}; largest compared prime={primes[len(expected)-1]}")
    if args.lmfdb_qexp:
        qexp = [int(n) for n in args.lmfdb_qexp.read_text().strip().rstrip(",").split(",")]
        covered = [p for p in primes if p < len(qexp)]
        assert all(trace[p] == qexp[p] for p in covered)
        print(f"LMFDB q-expansion matches={len(covered)}; largest compared prime={covered[-1]}")
    with args.output.open("wb") as out:
        with gzip.GzipFile(fileobj=out, mode="wb", mtime=0, filename="") as stream:
            stream.write(("p,ap\n" + "".join(f"{p},{a}\n" for p, a in trace.items())).encode())
    histogram(trace)


if __name__ == "__main__":
    main()
