"""Smooth part of Type II vs Type I: do they cancel?
Exactly: TypeI = -F*F*1, TypeII = (delta-F*1)*(mu-F) = mu - 2F + F*F*1, so TypeI + TypeII = mu - 2F
and the smooth mean m_U^2 of F*F*1 enters TypeI with -1 and TypeII with +1.
Energies E/X^2 (weight log*bump on sector (lo, hi]) of:
  I, II, S = m_U^2 log (smooth), II - S, I + S, I + II (= mu log on d > U)."""
import math
import numpy as np
from v1 import mobius
from v3 import series
from v4 import bump
from v5 import conv

def run(e, lo, hi, tag):
    X = 2**e; U = 16
    mu = mobius(hi).astype(float); d = np.arange(hi+1); L = np.log(np.maximum(d, 1)); w = bump(d, lo, hi)
    F = np.zeros(hi+1); F[1:U+1] = mu[1:U+1]
    one = np.ones(hi+1); one[0] = 0
    mU = sum(mu[a]/a for a in range(1, U+1))
    FF1 = conv(conv(F, F, hi), one, hi)
    I = -FF1; II = mu - 2*F + FF1; S = mU*mU*(d > 0)
    out = []
    for name, v in (("I", I), ("II", II), ("S", S), ("II-S", II - S), ("I+S", I + S), ("I+II", I + II)):
        T = series(X, v*L*w, lo, hi)
        out.append(f"{name}={T@T/(X*X):10.3f}")
    print(f"X=2^{e} {tag:6s} " + " ".join(out), flush=True)

def main():
    for e in (14, 16, 18, 20):
        X = 2**e; run(e, int(X**(2/3)), int(X**0.9), "middle")
    for e in (14, 16, 18):
        X = 2**e; run(e, int(X**0.9), 2*X, "top")

if __name__ == '__main__':
    main()
