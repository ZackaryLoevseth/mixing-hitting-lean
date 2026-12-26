# Uniform distance k(t) = max_x P_t(x,x)/pi_x - 1 against M = max E_pi H_y, h = max E_x H_y, T = max commute time, for every t > 0:
# k(xM) <= max_{u>=1} u e^{-ux};  k(xh) <= max_{u>=2} (u-1) e^{-ux};  k(xT) <= max_{p<=1/2} ((1-p)/p) e^{-x/(p(1-p))}.  Climb on the ratios.
# usage: theorem_1_4.py seed n seconds
import numpy as np, sys, time
seed, n, secs = int(sys.argv[1]), int(sys.argv[2]), float(sys.argv[3])
rng = np.random.default_rng(seed); t0 = time.time(); cnt = 0
X = [.03, .1, .3, .7, 1., 1.5, 3.]
p = np.linspace(1e-4, .5, 500001)
UM = [1/(np.e*x) if x < 1 else np.exp(-x) for x in X]; Uh = [np.exp(-1-x)/x if x < 1 else np.exp(-2*x) for x in X]; UT = [((1-p)/p*np.exp(-x/(p*(1-p)))).max() for x in X]
def vals(b, a):
    pi = np.exp(b-b.max()); pi /= pi.sum(); c = np.zeros((n, n)); iu = np.triu_indices(n, 1); c[iu] = np.exp(a); c += c.T
    rt = np.sqrt(pi); Mx = np.diag(c.sum(1)/pi) - c/np.outer(rt, rt); lam, Uu = np.linalg.eigh(Mx)
    lam = lam[1:]; F = Uu[:, 1:]/rt[:, None]; G = (F/lam) @ F.T; g = np.diag(G)
    T = (g[:, None]+g[None, :]-2*G).max(); h = (g[None, :]-G).max(); M = g.max(); F2 = F*F
    def k(t): return (F2 @ np.exp(-lam*t)).max()
    return np.array([k(x*M)/u for x, u in zip(X, UM)]+[k(x*h)/u for x, u in zip(X, Uh)]+[k(x*T)/u for x, u in zip(X, UT)])
best = np.zeros(3*len(X))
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
for i, nm in enumerate('MhT'): print('   %s:' % nm, '  '.join('x=%.2f %.6f' % (x, v) for x, v in zip(X, best[i*len(X):])))
