#!/usr/bin/env python3
"""Exact sextic-twist traces and modulo-9/18 frequency tables."""
import argparse
from collections import Counter
import csv
from io import StringIO
from math import isqrt
from pathlib import Path
import subprocess

DS = (2, 3, 4, 9, -1, -3, 6, 12, 18, 36)


def primary_generators(limit):
    """Yield p, a, b with p = a² + 3b², a = 1 mod 3 and b > 0."""
    sieve = bytearray(b"\1") * (limit + 1)
    sieve[:2] = b"\0\0"
    for p in range(2, isqrt(limit) + 1):
        if sieve[p]:
            sieve[p*p::p] = bytes((limit-p*p)//p + 1)
    pairs = {}
    for b in range(1, isqrt(limit // 3) + 1):
        for a in range(1, isqrt(limit - 3*b*b) + 1):
            p = a*a + 3*b*b
            if sieve[p] and p % 3 == 1:
                signed_a = a if a % 3 == 1 else -a
                assert p not in pairs or pairs[p] == (signed_a, b)
                pairs[p] = signed_a, b
    assert len(pairs) == sum(sieve[7::3])
    return sorted((p,a,b) for p,(a,b) in pairs.items())


def orientations(p, a, b):
    """Map a field root to the trace of α times the inverse lift of that root."""
    q = -a * pow(b, -1, p) % p
    z = (1 + q) * pow(2, -1, p) % p
    zi = (1 - q) * pow(2, -1, p) % p
    return {1: 2*a, p-1: -2*a, z: a+3*b, zi: a-3*b,
            (-z) % p: -a-3*b, (-zi) % p: -a+3*b}


def pari_check(gp, limit):
    ds = ",".join(map(str, DS))
    program = (f"ds=[{ds}]; E=vector(#ds,j,ellinit([0,0,0,0,ds[j]]));"
               f"forprime(p=5,{limit},print(p,\",\",concat(vector(#ds,j,Str(ellap(E[j],p),if(j<#ds,\",\",\"\"))))));")
    result = subprocess.run([gp, "-fq"], input=program, text=True,
                            capture_output=True, check=True)
    assert not result.stderr, result.stderr
    return {int(row[0]): tuple(map(int, row[1:])) for row in csv.reader(StringIO(result.stdout))}


def allowed_residues(d, r):
    """The upper set from the CM norm and the special characters of each D."""
    allowed = {t for t in range(18) if (4*r-t*t) % 9 in (0, 3) and t % 3 != 0}
    if d == 2:
        allowed = {t for t in allowed if (4*r-t*t) % 9 == 0}
    if d == -1:
        allowed = {t for t in allowed if t % 2 == 0}
    if d in (4, 9, -3, 36):
        allowed = {t for t in allowed if t % 3 == 2}
    if d == 4:
        allowed = {t for t in allowed if (t % 2 == 0) == ((4*r-t*t) % 9 == 0)}
    return sorted(allowed)


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--limit", type=int, default=10**7)
    parser.add_argument("--pari-limit", type=int, default=10**7)
    parser.add_argument("--gp", default="gp")
    parser.add_argument("--output", type=Path, default=Path("sextic-residues.csv"))
    args = parser.parse_args()
    pari = pari_check(args.gp, args.pari_limit)
    data = Counter()
    discrepancies = Counter()
    first_mismatch = {}
    checks = Counter()
    decoding = {}
    for p, a, b in primary_generators(args.limit):
        lookup = orientations(p, a, b)
        cb2 = pow(2, (p-1)//3, p) == 1
        cb3 = pow(3, (p-1)//3, p) == 1
        for index, d in enumerate(DS):
            root = pow(d, (p-1)//6, p)
            ap = lookup[root]
            if p in pari:
                assert pari[p][index] == ap, (p,d,ap,pari[p][index])
                checks[d] += 1
            cube = root in (1, p-1)
            square = pow(root, 3, p) == 1
            norm_gap = (4*p-ap*ap) % 9
            assert norm_gap in (0,3)
            cube_4d = pow(4*d, (p-1)//3, p) == 1
            assert (norm_gap == 0) == cube_4d, (p,d,ap)
            key = d, p%9, cube, square, cube_4d
            assert decoding.setdefault(key, ap%18) == ap%18
            assert (ap % 2 == 0) == cube
            assert ap % 3 == (2 if square else 1)
            if (norm_gap == 0) != cb2:
                discrepancies[d] += 1
                first_mismatch.setdefault(d, (p, ap, norm_gap, int(cb2)))
            data[d,p%9,ap%9,ap%18,int(cube),int(square),int(cb2),int(cb3),norm_gap] += 1
    for p, row in pari.items():
        if p % 3 == 2:
            assert all(a == 0 for a in row), (p,row)
    print("PARI checked split primes per curve:", dict(checks))
    print("PARI checked inert primes per curve:", sum(p % 3 == 2 for p in pari))
    print("Distinct decoding states; one trace residue each:", len(decoding))
    print("Disagreements with untwisted gap criterion (gap=0 iff 2 is cubic):", {d: discrepancies[d] for d in DS})
    print("First disagreements (p, trace, gap mod 9, 2 is cubic):", first_mismatch)
    with args.output.open("w", newline="") as stream:
        out = csv.writer(stream, lineterminator="\n")
        out.writerow(("D","p_mod9","ap_mod9","ap_mod18","D_cube","D_square","two_cube","three_cube","gap_mod9","count"))
        for key, count in sorted(data.items()):
            out.writerow((*key,count))
    for d in DS:
        print(f"D={d}")
        for r in (1,4,7):
            observed = sorted({v for (ds,pmod,_,v,*_) in data if ds == d and pmod == r})
            predicted = allowed_residues(d,r)
            assert set(observed) <= set(predicted), (d,r,observed,predicted)
            if args.limit == 10**7:
                assert observed == predicted, (d,r,observed,predicted)
            observed9 = sorted({x % 9 for x in observed})
            print(f"  p mod 9={r}: a_p mod 9 in {observed9}; a_p mod 18 in {observed}")


if __name__ == "__main__":
    main()
