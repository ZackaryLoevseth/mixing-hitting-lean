# d(t) against T = max commute time and h = max hitting time: is d(xT) <= U_T(x) = max_p (1-p) exp(-x/(p(1-p))) for x >= (2-sqrt2)/4,
# and d(xh) <= U_h(x) = max_{p<=1/2} (1-p) exp(-x/p) for x >= p0^2/(1-p0), p0 = (3-sqrt5)/2 ?   Climb on the ratio.
# usage: theorem_1_6.py seed n seconds
import numpy as np, sys, time
from scipy.optimize import minimize_scalar
seed, n, secs = int(sys.argv[1]), int(sys.argv[2]), float(sys.argv[3])
rng = np.random.default_rng(seed); t0 = time.time(); cnt = 0
def U(f):
    p = np.linspace(1e-4, .5, 200001); return f(p).max()
xT = [(2-2**.5)/4, .17, .2, .218, .25, .3, .4]; UT = [U(lambda p: (1-p)*np.exp(-x/(p*(1-p)))) for x in xT]
p0 = (3-5**.5)/2; xh = [p0**2/(1-p0), .27, .3, .33, .3549, .4, .45, .5, .7]; Uh = [U(lambda p: (1-p)*np.exp(-x/p)) for x in xh]
def vals(b, a):
    pi = np.exp(b-b.max()); pi /= pi.sum(); c = np.zeros((n, n)); iu = np.triu_indices(n, 1); c[iu] = np.exp(a); c += c.T
    rt = np.sqrt(pi); Mx = np.diag(c.sum(1)/pi) - c/np.outer(rt, rt); lam, Uu = np.linalg.eigh(Mx)
    lam = lam[1:]; F = Uu[:, 1:]/rt[:, None]; G = (F/lam) @ F.T; g = np.diag(G)
    T = (g[:, None]+g[None, :]-2*G).max(); h = (g[None, :]-G).max()
    def d(t): return (np.abs((F*np.exp(-lam*t)) @ F.T)*pi[None, :]).sum(1).max()/2
    return np.array([d(x*T)/u for x, u in zip(xT, UT)]+[d(x*h)/u for x, u in zip(xh, Uh)])
best = np.zeros(len(xT)+len(xh))
while time.time()-t0 < secs:
    sc = rng.uniform(.3, 2.8); b = rng.normal(0, sc*.8, n); a = rng.normal(0, sc*1.4, n*(n-1)//2); cur = vals(b, a); cnt += 1; o = rng.integers(len(best)); st = 1.
    best = np.maximum(best, cur)
    for it in range(150):
        b2, a2 = b.copy(), a.copy()
        if rng.random() < .5: b2[rng.integers(n)] += rng.normal(0, st)
        else: a2[rng.integers(len(a))] += rng.normal(0, st)
        if np.ptp(b2) > 11 or np.ptp(a2) > 13: continue
        new = vals(b2, a2); cnt += 1; best = np.maximum(best, new)
        if new[o] > cur[o]: b, a, cur = b2, a2, new
        else: st = max(st*.97, .02)
print('n', n, 'seed', seed, 'chains', cnt)
print('   T:', '  '.join('x=%.4f %.6f' % (x, v) for x, v in zip(xT, best))); print('   h:', '  '.join('x=%.4f %.6f' % (x, v) for x, v in zip(xh, best[len(xT):])))
