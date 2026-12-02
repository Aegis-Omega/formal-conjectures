#!/usr/bin/env python3
"""Run the archived integer Gram generator with exported rational endpoints.

The input JSON has tau (keys k=1..1500) and diagonal (keys n=0..360).
Each row gives lo and hi as strings containing exact rational numbers.
Requires the input SHA-256 and the original numerical-l138 source directory.
The output is an external residual certificate and its hash-bound receipt.
"""

import argparse
from fractions import Fraction
from hashlib import sha256
import json
from pathlib import Path
import subprocess
import sys


SOURCE_HASHES = {
    "gen_rr_gram2_probe.py": "365340c73cbf17605fc79567d8bafa00c6bd6a4e6a2f9fcf65de5cda86b47293",
    "cert43_float_proposal_exact_residual.py": "7b416bc35d42fcbb4fc0f2eeeec680c999dd3f61a1f3917251bca555481a0737",
    "verify_matrix_certificate.py": "82395df61909ef476c4461bfd9a1df48d300f9c3acf0372c08cafb04f6b57819",
}
SCALE = 2**48


def checked_read(path, expected_sha):
    data = path.read_bytes()
    digest = sha256(data).hexdigest()
    if digest != expected_sha:
        raise ValueError(f"{path.name}: SHA-256 {digest} != {expected_sha}")
    return data


def read_table(rows, index_key, indices):
    if not isinstance(rows, list):
        raise ValueError(f"{index_key}: expected a list")
    table = {}
    for row in rows:
        index = row[index_key]
        if type(index) is not int or index not in indices or index in table:
            raise ValueError(f"{index_key}: invalid or repeated index {index}")
        if not isinstance(row["lo"], str) or not isinstance(row["hi"], str):
            raise ValueError(f"{index_key}={index}: endpoints must be exact rational strings")
        lo, hi = (Fraction(row[key]) for key in ("lo", "hi"))
        if lo > hi:
            raise ValueError(f"{index_key}={index}: lower endpoint exceeds upper endpoint")
        low_scaled, high_scaled = lo * SCALE, hi * SCALE
        low_integer = low_scaled.numerator // low_scaled.denominator
        high_integer = -((-high_scaled.numerator) // high_scaled.denominator)
        table[index] = [low_integer, high_integer]
    missing = sorted(set(indices) - table.keys())
    if missing:
        raise ValueError(f"{index_key}: {len(missing)} missing indices, first {missing[0]}")
    return table


def exact_generator(source):
    # The checked source has stable boundaries around its synthetic input
    # section and the optional post-generation floating diagnostic.
    begin, end = source.index("# ---- synthetic boxes"), source.index("print('-- boxes")
    matrix_end = source.index("# smallest eigenvalue")
    replacement = """import json
boxes = json.load(open('outward-dyadic-boxes.json'))
P48 = 2 ** 48
tau = [boxes['tau'][str(k)] for k in range(1, NP + 1)]
diag = [boxes['diagonal'][str(n)] for n in range(KK + 1)]
tLit = [0] + [lo + hi for lo, hi in tau]
rtLit = [0] + [hi - lo for lo, hi in tau]
dLit = [lo + hi for lo, hi in diag]
rdLit = [hi - lo for lo, hi in diag]
"""
    return source[:begin] + replacement + source[end:matrix_end]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("boxes", type=Path)
    parser.add_argument("boxes_sha256")
    parser.add_argument("sources", type=Path)
    parser.add_argument("output", type=Path, help="new output directory")
    parser.add_argument("--validate-only", action="store_true")
    args = parser.parse_args()
    try:
        original = json.loads(checked_read(args.boxes, args.boxes_sha256))
        tau = read_table(original["tau"], "k", range(1, 1501))
        diagonal = read_table(original["diagonal"], "n", range(361))
        sources = {
            name: checked_read(args.sources / name, digest)
            for name, digest in SOURCE_HASHES.items()
        }
        generator = exact_generator(sources["gen_rr_gram2_probe.py"].decode()).encode()
        compile(generator, "gen_rr_exact.py", "exec")
    except (OSError, ValueError, TypeError, KeyError, SyntaxError) as exc:
        parser.exit(1, f"{exc}\n")

    print(f"Validated {len(tau)} tau and {len(diagonal)} diagonal endpoints and generator hashes.")
    if args.validate_only:
        return

    try:
        args.output.mkdir()
    except OSError as exc:
        parser.exit(1, f"{exc}\n")
    (args.output / "outward-dyadic-boxes.json").write_text(json.dumps({
        "denominator_power2": 48, "tau": tau, "diagonal": diagonal,
    }, sort_keys=True) + "\n")
    (args.output / "gen_rr_exact.py").write_bytes(generator)
    scripts = ("cert43_float_proposal_exact_residual.py", "verify_matrix_certificate.py")
    for name in scripts:
        (args.output / name).write_bytes(sources[name])

    # The three zero placeholders are the synthetic radii from the original
    # command line. Only the actual endpoint widths enter the exact generator.
    names = ["gen_rr_exact.py", "13/8", "1500", "7/5", "63", "0", "0", "0", "360", "19", "13"]
    subprocess.run([sys.executable, *names], cwd=args.output, check=True)
    subprocess.run([sys.executable, scripts[0], "96"], cwd=args.output, check=True)
    matrix, factor = "rr43_data.pkl", "cert43_96.pkl"
    output = subprocess.check_output([sys.executable, scripts[1], matrix, factor], cwd=args.output)
    receipt = json.loads(output)
    if (receipt["status"] != "PASS_exact_matrix_positive_definite" or
            receipt["dimension"] != 719 or receipt["source_Pscale"] != 528 or receipt["q"] != 96 or
            receipt["matrix_sha256"] != sha256((args.output / matrix).read_bytes()).hexdigest() or
            receipt["certificate_sha256"] != sha256((args.output / factor).read_bytes()).hexdigest()):
        raise ValueError("exact verifier receipt does not match regenerated artifacts")
    receipt.update(
        input_endpoint_sha256=args.boxes_sha256,
        outward_endpoint_sha256=sha256((args.output / "outward-dyadic-boxes.json").read_bytes()).hexdigest(),
        exact_generator_sha256=sha256(generator).hexdigest(),
    )
    (args.output / "receipt.json").write_text(json.dumps(receipt, indent=2) + "\n")
    print(f"External exact residual certificate bound to {receipt['matrix_sha256']}.")


if __name__ == "__main__":
    main()
