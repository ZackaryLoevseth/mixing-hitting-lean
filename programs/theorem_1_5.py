# Test: s(t) <= exp(-4t/T) for t >= T/4 and dbar(t) <= exp(-4t/T) for t >= T/8, T = largest commute time (reversible chains)
# usage: theorem_1_5.py seed n seconds
import numpy as np, sys, time
seed, n, secs = int(sys.argv[1]), int(sys.argv[2]), float(sys.argv[3])
rng = np.random.default_rng(seed); t0 = time.time(); cnt = 0
XS = [.25, .3, .5, 1.]; XD = [.125, .15, .2, .25, .4]; ms = np.zeros(len(XS)); md = np.zeros(len(XD)); mt = 0
def ev(b, a):
    pi = np.exp(b-b.max()); pi /= pi.sum(); c = np.zeros((n, n)); iu = np.triu_indices(n, 1); c[iu] = np.exp(a); c += c.T
    rt = np.sqrt(pi); M = np.diag(c.sum(1)/pi) - c/np.outer(rt, rt); lam, U = np.linalg.eigh(M)
    lam = lam[1:]; F = U[:, 1:]/rt[:, None]                       # eigenfunctions, orthonormal in L2(pi)
    G = (F/lam) @ F.T; g = np.diag(G); T = (g[:, None]+g[None, :]-2*G).max()
    return pi, lam, F, T, g.max()
def vals(b, a):
    pi, lam, F, T, gm = ev(b, a); r1, r2 = [], []
    for x in XS: r1.append((-(F*np.exp(-lam*x*T)) @ F.T).max()*np.exp(4*x))
    for x in XD:
        p = ((F*np.exp(-lam*x*T)) @ F.T)*pi[None, :]
        r2.append((np.abs(p[:, None, :]-p[None, :, :]).sum(2)/2).max()*np.exp(4*x))
    return np.array(r1), np.array(r2), T/(4*gm)
while time.time()-t0 < secs:
    sc = rng.uniform(.3, 3.5); b = rng.normal(0, sc*.8, n); a = rng.normal(0, sc*1.5, n*(n-1)//2)
    r1, r2, q = vals(b, a); cnt += 1; obj = rng.integers(0, len(XS)+len(XD)); cur = np.concatenate([r1, r2]); st = 1.
    for it in range(150):                                          # climb on one of the nine ratios
        b2, a2 = b.copy(), a.copy()
        if rng.random() < .5: b2[rng.integers(n)] += rng.normal(0, st)
        else: a2[rng.integers(len(a))] += rng.normal(0, st)
        if np.ptp(b2) > 14 or np.ptp(a2) > 16: continue
        r1, r2, q = vals(b2, a2); cnt += 1; new = np.concatenate([r1, r2]); ms = np.maximum(ms, r1); md = np.maximum(md, r2); mt = max(mt, q)
        if new[obj] > cur[obj]: b, a, cur = b2, a2, new
        else: st = max(st*.97, .02)
print('n', n, 'chains', cnt, 'max s*exp(4x) at x =', XS, np.round(ms, 6), 'max dbar*exp(4x) at x =', XD, np.round(md, 6), 'max T/(4 max E_pi H)', round(mt, 6))
