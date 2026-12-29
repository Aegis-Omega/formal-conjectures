"""kappa=0.05 anomaly (v8): split the Type II shell sum into main term + remainder.
Exactly, alpha*beta = (delta - F*1)*(mu - F) = mu - 2F + F*F*1   (since 1*mu = delta).
F*F*1(d) = sum_{ab|d, a,b<=U} mu(a)mu(b) has mean density m_U^2, m_U = sum_{a<=U} mu(a)/a.
So s_k = m_U^2 * sum_shell log d  +  r_k,  and we measure r_k against random-sign size,
separately for the mu part and the (F*F*1 - m_U^2) part."""
import numpy as np
from v1 import mobius
from v5 import conv

def main():
    for e in (18, 20, 22):
        X = 2**e; U = 16; hi = 2*X
        mu = mobius(hi).astype(float); d = np.arange(hi+1); c = np.log(np.maximum(d, 1))
        F = np.zeros(hi+1); F[1:U+1] = mu[1:U+1]
        one = np.ones(hi+1); one[0] = 0
        mU = sum(mu[a]/a for a in range(1, U+1))
        FF1 = conv(conv(F, F, hi), one, hi)
        a = (mu - 2*F + FF1)*c
        alpha = -conv(F, one, hi); alpha[1] += 1
        assert np.allclose(a, conv(alpha, mu - F, hi)*c)      # identity check
        parts = {'total': a, 'main m_U^2 log': mU*mU*c*(d > 0), 'mu*log': mu*c,
                 'FF1-m_U^2': (FF1 - mU*mU)*c*(d > 0)}
        Csq = np.cumsum(a*a)
        ns = np.linspace(X, 2*X-1, 2000).astype(int)
        for kappa in (0.05, 0.1, 0.2):
            k = max(1, int(X**kappa)); top, bot = ns//k, ns//(k+1)
            rnd = np.mean(np.sqrt(Csq[top] - Csq[bot]))
            out = []
            for name, v in parts.items():
                C = np.cumsum(v); s = C[top] - C[bot]
                out.append(f"{name}={np.sqrt(np.mean(s*s))/rnd:7.3f}")
            print(f"X=2^{e} kappa={kappa:.2f} k={k:3d} m_U={mU:+.4f}  rms/random: " + "  ".join(out), flush=True)

if __name__ == '__main__':
    main()
