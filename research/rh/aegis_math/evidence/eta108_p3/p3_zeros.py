#!/usr/bin/env python3
"""Numerical check of the open premise P3 of AegisERH.EtaRay108.after_dirichlet up to a height T.

Lean object (AegisERH/EtaFricke108.lean, l.79): phi t = F(I*t/sqrt 108), F z = eta(6z)*eta(18z).
Hence phi(t) = sum_{m>=1} c(m) exp(-a*m*t), a = 2*pi/sqrt(108), sum c(m) q^m = q*prod(1-q^{6n})(1-q^{18n}),
and mellin phi s = Lam(s) = Gamma(s) a^{-s} L(s), L(s) = sum c(m) m^{-s} (= L_eta of the package).
With phi(1/t) = t*phi(t) (EtaFricke108.phi_feq):  Lam(s) = int_0^inf (e^{us} + e^{u(1-s)}) phi(e^u) du.

Method (no input from the package beyond the definition above):
  * N(T) = #zeros of Lam with 0 < Im s < T (with multiplicity), by the argument principle:
    N(T) = (theta(T) + arg L(1/2+iT))/pi, theta(T) = Im logGamma(1/2+iT) - T log a, arg L tracked
    continuously from s = 2 (Re L(2+it) > 0 since sum_{m>=2} |c(m)| m^-2 < 1) to s = 1/2+iT.
  * Z = #sign changes of the real function Lam(1/2+i tau) on (0, T].
  Z = N(T) means: every zero with 0 < Im s < T is simple and lies on Re s = 1/2, so P3 holds for
  5/4 < Im s < T. Evidence kind: numerical (mpmath, no interval arithmetic).

Usage: p3_zeros.py T dps n1 [h1 U1 n2 h2 U2 stride refine]
  grid 1: n1 Gauss-Legendre nodes per panel of width h1 on [0, U1] (scan, N(T), zeros);
  grid 2: n2 nodes per panel of width h2 on [0, U2] (N(T) again; values at every stride-th bracket);
  refine: "direct" (Illinois on grid 1) or "interp" (Illinois on 10- and 14-point interpolants of the scan).
  Defaults 0.25 6.5 n1+16 0.2 7 1 direct reproduce the runs at heights 100 and 200.
"""
import sys, json, time, platform
import mpmath as mp

T_REQ = float(sys.argv[1]) if len(sys.argv) > 1 else 100.0
DPS = int(sys.argv[2]) if len(sys.argv) > 2 else 130
NGL = int(sys.argv[3]) if len(sys.argv) > 3 else 64
H1 = sys.argv[4] if len(sys.argv) > 4 else "0.25"
U1 = sys.argv[5] if len(sys.argv) > 5 else "6.5"
NGL2 = int(sys.argv[6]) if len(sys.argv) > 6 else NGL + 16
H2 = sys.argv[7] if len(sys.argv) > 7 else "0.2"
U2 = sys.argv[8] if len(sys.argv) > 8 else "7"
XSTRIDE = int(sys.argv[9]) if len(sys.argv) > 9 else 1
REFINE = sys.argv[10] if len(sys.argv) > 10 else "direct"
assert REFINE in ("direct", "interp")
try:
    from gmpy2 import mpz          # exact integers, same values as int, faster
except ImportError:
    mpz = int
mp.mp.dps = DPS
t0 = time.time()
def log(*a):
    print(f"[{time.time()-t0:7.1f}s]", *a, file=sys.stderr, flush=True)

A = 2 * mp.pi / mp.sqrt(108)

# ---- coefficients: pentagonal theorem for both products, checked against direct expansion
def pent(scale, lim):
    K = int((2 * lim / (3 * scale)) ** 0.5) + 3
    return [(scale * (k * (3 * k - 1) // 2), -1 if k % 2 else 1)
            for k in range(-K, K + 1) if scale * (k * (3 * k - 1) // 2) <= lim]

def coeffs(X):
    c = [0] * (X + 1)
    for e1, s1 in pent(6, X - 1):
        for e2, s2 in pent(18, X - 1):
            if 1 + e1 + e2 <= X:
                c[1 + e1 + e2] += s1 * s2
    return c

def coeffs_direct(X):
    P = [0] * X; P[0] = 1
    for step in (6, 18):
        for n in range(1, (X - 1) // step + 1):
            e = step * n
            for k in range(X - 1, e - 1, -1):
                P[k] -= P[k - e]
    return [0] + P

XC = 60000
c = coeffs(XC)
chk = {}
chk["pentagonal_equals_product_m<=600"] = (c[:601] == coeffs_direct(600))
sieve = bytearray([1]) * 2001; sieve[0] = sieve[1] = 0
for i in range(2, 45):
    if sieve[i]:
        sieve[i*i::i] = bytearray(len(sieve[i*i::i]))
primes = [p for p in range(2, 2001) if sieve[p]]
bad = []
for p in primes:
    if p % 3 == 1:
        want = 2 if pow(2, (p - 1) // 3, p) == 1 else -1
    else:
        want = 0
    if c[p] != want: bad.append(p)
    if p % 6 == 5 and p * p <= XC and c[p * p] != 1: bad.append(p * p)
chk["primes<=2000_rule"] = {"rule": "c(p)=2 if p=1 mod 3 and 2 is a cube mod p, -1 if p=1 mod 3 otherwise, 0 if p=2,3 or p=2 mod 3; c(p^2)=1 for p=5 mod 6",
                           "primes_checked": len(primes), "mismatches": bad}
chk["c(1),c(7),c(31),c(43),c(91)"] = [c[1], c[7], c[31], c[43], c[91]]
chk["support_only_m=1_mod_6"] = all(c[m] == 0 for m in range(XC + 1) if m % 6 != 1)
B2 = mp.fsum(abs(c[m]) * mp.mpf(m) ** -2 for m in range(2, XC + 1) if c[m])
chk["sum_{2<=m<=60000}|c(m)|m^-2 (tail < 2e-4)"] = mp.nstr(B2, 8)
log("coefficients ok", chk["primes<=2000_rule"]["mismatches"])

def phi(t, X=XC):
    r = mp.exp(-A * t); r6 = r ** 6; rm = r; s = mp.mpf(0)
    tiny = mp.mpf(2) ** (-mp.mp.prec - 40)
    for m in range(1, X + 1, 6):
        if c[m]: s += c[m] * rm
        rm *= r6
        if rm < tiny: break
    return s

chk["fricke |phi(1/t)-t*phi(t)| at t=0.4,0.7,1.6"] = [mp.nstr(abs(phi(1 / mp.mpf(t)) - mp.mpf(t) * phi(mp.mpf(t))), 3) for t in ("0.4", "0.7", "1.6")]

# ---- composite Gauss-Legendre grid on [0, U]
def gl_nodes(n):
    xs, ws, eps = [], [], mp.mpf(2) ** (-mp.mp.prec + 8)
    def leg(x):
        p0, p1 = mp.mpf(1), x
        for k in range(2, n + 1):
            p0, p1 = p1, ((2 * k - 1) * x * p1 - (k - 1) * p0) / k
        return p1, n * (x * p1 - p0) / (x * x - 1)
    for i in range(1, n // 2 + 1):
        x = mp.cos(mp.pi * (i - mp.mpf(1) / 4) / (n + mp.mpf(1) / 2))
        for _ in range(200):
            p, dp = leg(x); dx = p / dp; x -= dx
            if abs(dx) < eps: break
        p, dp = leg(x)
        w = 2 / ((1 - x * x) * dp * dp)
        xs += [x, -x]; ws += [w, w]
    return xs, ws

class Grid:
    def __init__(self, n, h, U):
        xs, ws = gl_nodes(n)
        h = mp.mpf(h); K = int(round(float(mp.mpf(U) / h)))
        self.desc = {"nodes_per_panel": n, "panel": str(h), "U": str(mp.mpf(U)), "nodes": n * K}
        self.u, self.w = [], []
        for k in range(K):
            for x, w in zip(xs, ws):
                self.u.append(k * h + h * (x + 1) / 2); self.w.append(h * w / 2)
        self.ph = [phi(mp.exp(u)) for u in self.u]
        self.Aline = [2 * w * mp.exp(u / 2) * f for u, w, f in zip(self.u, self.w, self.ph)]
        self.B = [w * f for w, f in zip(self.w, self.ph)]
    def lam_line(self, tau):   # Lam(1/2 + i tau), real
        return mp.fdot(self.Aline, [mp.cos(tau * u) for u in self.u])
    def M(self, s):
        sig, tau = mp.re(s), mp.im(s); re = im = mp.mpf(0)
        for u, b in zip(self.u, self.B):
            e1, e2 = mp.exp(u * sig), mp.exp(u * (1 - sig))
            re += b * (e1 + e2) * mp.cos(tau * u); im += b * (e1 - e2) * mp.sin(tau * u)
        return mp.mpc(re, im)
    def L(self, s):
        return mp.power(A, s) * self.M(s) / mp.gamma(s)

def count_N(g, T):
    theta = mp.im(mp.loggamma(mp.mpc(0.5, T))) - T * mp.log(A)
    cosT = [mp.cos(T * u) for u in g.u]; sinT = [mp.sin(T * u) for u in g.u]
    def Lsig(sig):
        re = im = mp.mpf(0)
        for u, b, ct, st in zip(g.u, g.B, cosT, sinT):
            e1, e2 = mp.exp(u * sig), mp.exp(u * (1 - sig))
            re += b * (e1 + e2) * ct; im += b * (e1 - e2) * st
        s = mp.mpc(sig, T)
        return mp.power(A, s) * mp.mpc(re, im) / mp.gamma(s)
    n0 = 120
    sig = [mp.mpf(2) - (mp.mpf(3) / 2) * k / n0 for k in range(n0 + 1)]
    vals = [Lsig(x) for x in sig]
    total = mp.arg(vals[0]); evals = len(vals); maxinc = mp.mpf(0)
    def seg(sa, sb, La, Lb, depth):
        nonlocal evals, maxinc
        inc = mp.arg(Lb / La)
        if abs(inc) > mp.mpf("0.3") and depth < 40:
            sm = (sa + sb) / 2; Lm = Lsig(sm); evals += 1
            return seg(sa, sm, La, Lm, depth + 1) + seg(sm, sb, Lm, Lb, depth + 1)
        maxinc = max(maxinc, abs(inc))
        return inc
    for i in range(n0):
        total += seg(sig[i], sig[i + 1], vals[i], vals[i + 1], 0)
    Nf = (theta + total) / mp.pi
    return Nf, {"theta_over_pi": mp.nstr(theta / mp.pi, 25), "S": mp.nstr(total / mp.pi, 25),
                "L(2+iT)": mp.nstr(vals[0], 12), "evaluations": evals, "max_arg_step": mp.nstr(maxinc, 4)}

def illinois(f, a, b, fa, fb, tol):
    for _ in range(100):
        x = b - fb * (b - a) / (fb - fa); fx = f(x)
        if fx == 0: return x
        if (fx > 0) != (fb > 0): a, fa = b, fb
        else: fa = fa / 2
        b, fb = x, fx
        if abs(b - a) < tol: return b
    return b

g1 = Grid(NGL, H1, U1)
log("grid 1", g1.desc)
# independent check of the Mellin machinery: Dirichlet series at Re s = 3
dchk = []
for tau in (0, 10, "37.5", T_REQ):
    s = mp.mpc(3, mp.mpf(tau))
    Ld = mp.fsum(c[m] * mp.power(m, -s) for m in range(1, XC + 1) if c[m])
    Lm = g1.L(s)
    dchk.append({"tau": str(tau), "rel_diff": mp.nstr(abs(Ld - Lm) / abs(Ld), 3)})
chk["dirichlet(m<=60000) vs mellin at Re s=3 (tail ~1.5e-9)"] = dchk
chk["M(sigma)>0 at sigma=0,1/4,1/2,3/4,1"] = [mp.nstr(mp.re(g1.M(mp.mpf(x))), 8) for x in ("0", "0.25", "0.5", "0.75", "1")]
log("dirichlet/mellin", dchk)

# ---- scan Lam(1/2+i tau) on [0, T] in fixed point (Chebyshev recurrence for cos(k*dt*u))
dt = mp.mpf("0.02"); nsteps = int(round(T_REQ / float(dt)))
P = mp.mp.prec + 40; SC = 1 << P
fx = lambda x: int(mp.nint(mp.ldexp(x, P)))
Ai = [mpz(fx(a)) for a in g1.Aline]
Di = [mpz(fx(2 * mp.cos(dt * u))) for u in g1.u]
C0 = [mpz(SC)] * len(Ai); C1 = [mpz(fx(mp.cos(dt * u))) for u in g1.u]
S = [int(sum(Ai) * SC), int(sum(a * x for a, x in zip(Ai, C1)))]
for k in range(2, nsteps + 1):
    C0, C1 = C1, [((d * x) >> P) - y for d, x, y in zip(Di, C1, C0)]
    S.append(int(sum(a * x for a, x in zip(Ai, C1))))
    if k % 5000 == 0: log("scan", k)
log("scan done", nsteps, "steps")
lamk = lambda k: mp.ldexp(mp.mpf(S[k]), -2 * P)
# end point: the sample in the last 0.5 that is farthest from a zero (largest |Lam| e^{pi tau/2})
cand = range(nsteps - 25, nsteps + 1)
kend = max(cand, key=lambda k: abs(lamk(k)) * mp.exp(mp.pi * k * dt / 2))
Tend = kend * dt
signs = [1 if S[k] > 0 else -1 for k in range(kend + 1)]
brackets = [k for k in range(kend) if signs[k] != signs[k + 1]]
log("sign changes", len(brackets), "Tend", mp.nstr(Tend, 6))

Nf, Ninfo = count_N(g1, Tend)
log("N(T) grid1", mp.nstr(Nf, 20))

g2 = Grid(NGL2, H2, U2)
log("grid 2", g2.desc)
Nf2, Ninfo2 = count_N(g2, Tend)
log("N(T) grid2", mp.nstr(Nf2, 20))
worst = None; nx = 0
for k in brackets[::XSTRIDE]:
    for kk in (k, k + 1):
        nx += 1
        v1 = lamk(kk); v2 = g2.lam_line(kk * dt)
        r = abs(v1 - v2) / abs(v2)
        worst = r if worst is None or r > worst else worst
log("grid cross-check max rel diff", mp.nstr(worst, 3))

def interp_root(k, npts):
    lo = max(0, min(k - npts // 2 + 1, nsteps - npts + 1))
    xs = [j * dt for j in range(lo, lo + npts)]
    ys = [lamk(j) * mp.exp(mp.pi * x / 2) for j, x in zip(range(lo, lo + npts), xs)]
    def p(x):                      # Neville
        q = list(ys)
        for m in range(1, npts):
            for i in range(npts - m):
                q[i] = ((x - xs[i + m]) * q[i] + (xs[i] - x) * q[i + 1]) / (xs[i] - xs[i + m])
        return q[0]
    a, b = k * dt, (k + 1) * dt
    return illinois(p, a, b, p(a), p(b), mp.mpf(10) ** -20)

zeros = []; idiff = mp.mpf(0)
for k in brackets:
    if REFINE == "direct":
        a, b = k * dt, (k + 1) * dt
        z = illinois(g1.lam_line, a, b, lamk(k), lamk(k + 1), mp.mpf(10) ** -14)
    else:
        z = interp_root(k, 14); idiff = max(idiff, abs(z - interp_root(k, 10)))
    zeros.append(z)
log("zeros refined", len(zeros), REFINE)
gaps = [zeros[i + 1] - zeros[i] for i in range(len(zeros) - 1)]
N_int = int(mp.nint(Nf))
out = {
    "statement": "P3 = forall s, 1/2 < Re s -> Re s < 1 -> 5/4 < Im s -> mellin EtaFricke108.phi s != 0",
    "lean_object": "AegisERH/EtaFricke108.lean l.79: phi t = F (I * (t / sqrt 108)), F z = eta (6 z) * eta (18 z)",
    "evidence_kind": "numerical",
    "parameters": {"T_requested": T_REQ, "dps": DPS, "scan_step": str(dt), "grid1": g1.desc, "grid2": g2.desc}
                  | ({} if (XSTRIDE, REFINE) == (1, "direct") else {"cross_check_stride": XSTRIDE, "refine": REFINE}),
    "checks": chk,
    "count": {"T": mp.nstr(Tend, 10), "N(T)_grid1": mp.nstr(Nf, 25), "N(T)_grid2": mp.nstr(Nf2, 25),
              "N(T)": N_int, "dist_to_integer": mp.nstr(abs(Nf - N_int), 3),
              "grid1": Ninfo, "grid2": Ninfo2,
              "sign_changes_on_line": len(brackets),
              "scan_vs_grid2_max_rel_diff_at_bracket_ends": mp.nstr(worst, 3)}
             | ({} if XSTRIDE == 1 else {"cross_check_points": nx}),
    "result": {"all_zeros_below_T_simple_on_line": len(brackets) == N_int and abs(Nf - N_int) < mp.mpf(10) ** -10
                                                   and abs(Nf2 - N_int) < mp.mpf(10) ** -10,
               "first_zero": mp.nstr(zeros[0], 15) if zeros else None,
               "min_gap": mp.nstr(min(gaps), 8) if gaps else None,
               "zeros": [mp.nstr(z, 14) for z in zeros]}
              | ({} if REFINE == "direct" else {"interp_10_vs_14_point_max_diff": mp.nstr(idiff, 3)}),
    "env": {"python": platform.python_version(), "mpmath": mp.__version__, "backend": mp.libmp.BACKEND},
    "runtime_s": round(time.time() - t0, 1),
}
print(json.dumps(out, indent=1))
