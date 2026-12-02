#!/usr/bin/env python3
"""Recompute a packed Gram residual bound from the saved exact matrix.

Usage: python3 verify_matrix_certificate.py rr43_data.pkl cert43_96.pkl

Inputs are locally generated Python pickle files. This verifies their integer
matrix certificate; it does not establish the analytic interval enclosures
used to construct the matrix, and is not a Lean kernel replay.
"""
from __future__ import annotations

import hashlib
import json
from pathlib import Path
import pickle
import resource
import sys
import time


def require(condition: bool, message: str) -> None:
    if not condition:
        raise ValueError(message)


def main() -> None:
    start = time.monotonic()
    matrix_path, cert_path = map(Path, sys.argv[1:3])
    matrix_bytes, cert_bytes = matrix_path.read_bytes(), cert_path.read_bytes()
    matrix, cert = pickle.loads(matrix_bytes), pickle.loads(cert_bytes)
    p, lower = matrix["P"], cert["L"]
    n = len(p)
    q, eps, claimed_eta = cert["q"], cert["eps"], cert["eta"]
    source_scale = matrix["Pscale"]
    scale, rescale = cert["certificate_Pscale"], cert["positive_rescale_pow2"]
    dd = cert["dd"]
    require(n > 0 and len(lower) == n and len(dd) == n, "dimension mismatch")
    require(all(len(row) == n for row in p + lower), "matrix is not square")
    require(all(type(v) is int for row in p + lower for v in row), "noninteger entry")
    require(all(type(x) is int for x in [q, eps, claimed_eta, source_scale, scale, rescale] + dd),
            "noninteger certificate parameter")
    require(q > 0 and eps > 0 and claimed_eta >= 0, "invalid residual parameters")
    require(cert["source_Pscale"] == source_scale and scale + rescale == source_scale,
            "scale is not bound to the original matrix")
    require(all(x >= 0 for x in dd), "negative packed diagonal exponent")
    require(cert["e"] == [-x for x in dd], "inconsistent normalization exponents")
    require(all(p[i][j] == p[j][i] for i in range(n) for j in range(i)),
            "matrix is not symmetric")
    require(all(lower[i][j] == 0 for i in range(n) for j in range(i + 1, n)),
            "certificate factor is not lower triangular")
    require(all(p[i][i] > 0 for i in range(n)), "nonpositive source diagonal")
    require(cert["B"] == max(abs(v) for row in lower for v in row),
            "incorrect bound on factor entries")

    # 2^q (D (2^rescale P) D)_ij = p_ij / 2^(scale-q+dd_i+dd_j).
    # A closed integer interval encloses each such exact rational entry.
    # Symmetry lets us compute each Gram entry once and update both row sums.
    rows = [0] * n
    enclosed_entries = 0
    for i in range(n):
        li = lower[i]
        for j in range(i + 1):
            exponent = scale - q + dd[i] + dd[j]
            require(exponent >= 0, "this verifier requires a nonnegative interval exponent")
            denominator = 1 << exponent
            lo = p[i][j] // denominator
            hi = lo + 1
            require(lo * denominator <= p[i][j] <= hi * denominator,
                    "integer interval does not enclose the matrix entry")
            lj = lower[j]
            center = sum(li[k] * lj[k] for k in range(j + 1))
            if i == j:
                center += eps
            bound = max(hi - center, center - lo)
            require(bound >= 0, "invalid absolute residual bound")
            rows[i] += bound
            if i != j:
                rows[j] += bound
            enclosed_entries += 1 if i == j else 2
    actual_eta = max(rows)
    require(actual_eta <= claimed_eta, "stored eta understates the recomputed residual")
    require(claimed_eta < eps, "residual does not establish a positive margin")

    # The real symmetric residual E has spectral norm at most its maximum
    # absolute row sum. Thus L L^T + eps I + E is positive definite because
    # eps - eta > 0. Invertible diagonal congruence and positive scalar
    # multiplication transport that conclusion to the original exact matrix.
    result = {
        "status": "PASS_exact_matrix_positive_definite",
        "dimension": n,
        "q": q,
        "eps": eps,
        "stored_eta": claimed_eta,
        "recomputed_eta": actual_eta,
        "stored_eta_matches": actual_eta == claimed_eta,
        "positive_integer_margin": eps - actual_eta,
        "enclosed_entries": enclosed_entries,
        "source_Pscale": source_scale,
        "certificate_Pscale": scale,
        "positive_rescale_pow2": rescale,
        "matrix_sha256": hashlib.sha256(matrix_bytes).hexdigest(),
        "certificate_sha256": hashlib.sha256(cert_bytes).hexdigest(),
        "verifier_sha256": hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
        "elapsed_seconds": round(time.monotonic() - start, 3),
        "peak_rss_KiB": resource.getrusage(resource.RUSAGE_SELF).ru_maxrss,
        "scope": "Exact positivity of the saved integer-scaled matrix only. Analytic interval enclosures and the Lean window theorem are not verified by this program.",
    }
    print(json.dumps(result, indent=2))


if __name__ == "__main__":
    main()
