"""Propose a Gram residual certificate for the saved exact check matrix P.

For P' = 2^16 P, use D = diag(2^-dd_i) = diag(2^e_i) and C = D P' D.
The numerical proposal chooses eps and an integer L; exact arithmetic checks
2^q C = L L^T + eps Id + E and bounds every absolute residual row sum by eta.
A rejected eta >= eps exits nonzero before writing or overwriting a certificate.
The independent saved-input verifier remains the decisive positivity check;
this script does not execute Lean's packed check or assemble a window theorem.
usage: python3 cert43_float_proposal_exact_residual.py q
"""
import pickle
import sys
import time
from fractions import Fraction as Fr

import mpmath as mp

t0 = time.time()
q = int(sys.argv[1])
d = pickle.load(open('rr43_data.pkl', 'rb'))
Pint = d['P']
# Positive global rescaling makes the packed dd exponents nonnegative.
# This certifies 2^16 times the original exact matrix; positivity is equivalent.
POSITIVE_RESCALE_POW2 = 16
PS = d['Pscale'] - POSITIVE_RESCALE_POW2
P = [[Fr(x, 2 ** PS) for x in r] for r in Pint]
n = len(P)
# e_i with P_ii 4^e_i in [1/2, 2): P~_ij = P_ij 2^(e_i + e_j)
e = []
for i in range(n):
    x = P[i][i]
    assert x > 0
    k = 0
    while x * Fr(4) ** k >= 2:
        k -= 1
    while x * Fr(4) ** k < Fr(1, 2):
        k += 1
    e.append(k)
Pt = [[P[i][j] * Fr(2) ** (e[i] + e[j]) for j in range(n)] for i in range(n)]
print('-- exponents e_i from %d to %d' % (min(e), max(e)), file=sys.stderr)
# Numerical proposal only. Every acceptance inequality below uses exact integers/Fractions.
# A numerical eigenvalue/Cholesky error causes the residual check to fail, never to pass falsely.
import numpy as np
from scipy.linalg import eigvalsh, cholesky
assert q % 2 == 0, "the packed scale requires even q"
M = np.array([[float(x) for x in r] for r in Pt], dtype=np.float64)
ev = eigvalsh(M, check_finite=True)
lmin, lmax = float(ev[0]), float(ev[-1])
print('-- scaled float64 proposal: lambda_min %.17g lambda_max %.17g (%.1fs)' % (
    lmin, lmax, time.time() - t0), file=sys.stderr, flush=True)
S = 2 ** q
eps = int(lmin / 2 * S)
assert eps > 0
Mc = M.copy()
for i in range(n):
    Mc[i, i] -= eps / S
C = cholesky(Mc, lower=True, check_finite=True)
half = 2 ** (q // 2)
L = [[int(np.rint(C[i, k] * half)) if k <= i else 0 for k in range(n)] for i in range(n)]
SI = 2 ** q
dd = [-x for x in e]
assert all(x >= 0 for x in dd)
lo = [[Pint[i][j] >> (PS - q + dd[i] + dd[j]) for j in range(n)] for i in range(n)]
hi = [[lo[i][j] + 1 for j in range(n)] for i in range(n)]
for i in range(n):
    for j in range(n):
        assert lo[i][j] <= Pt[i][j] * SI <= hi[i][j]
eta = 0
for i in range(n):
    row = 0
    for j in range(n):
        c = sum(L[i][k] * L[j][k] for k in range(min(i, j) + 1)) + (eps if i == j else 0)
        row += max(hi[i][j] - c, c - lo[i][j])
    eta = max(eta, row)
B = max(abs(v) for r in L for v in r)
K = (n * n * 4 * B * B).bit_length() + 1
print('-- q %d  eps %d  eta %d  ok %s  B bits %d  base 2^%d  (%.1fs)' % (
    q, eps, eta, eta < eps, B.bit_length(), K, time.time() - t0), file=sys.stderr)
if eta >= eps:
    raise SystemExit('certificate rejected: exact residual eta=%d is not below eps=%d; no certificate written' % (eta, eps))
chars = sum(len(str(v)) + 2 for r in L for v in r[:])
print('-- certL text ~ %d KB' % (chars // 1024), file=sys.stderr)
pickle.dump({'dd': dd, 'e': e, 'L': L, 'eps': eps, 'eta': eta, 'B': B, 'K': K, 'q': q, 'source_Pscale': d['Pscale'], 'certificate_Pscale': PS, 'positive_rescale_pow2': POSITIVE_RESCALE_POW2}, open('cert43_%d.pkl' % q, 'wb'))
