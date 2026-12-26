# All parameters of Aldous-Fill Theorem 4.6 against tau0, T (max commute), M = max_y E_pi H_y, h = max E_x H_y; also d(t) <= exp(-t/M)/2 at t = M/2, M ln 2, 2M
# usage: theorem_1_6_M.py seed n seconds
import numpy as np, sys, time, itertools
seed, n, secs = int(sys.argv[1]), int(sys.argv[2]), float(sys.argv[3])
rng = np.random.default_rng(seed); t0 = time.time(); cnt = 0
sets = [np.array(A) for r in range(1, n) for A in itertools.combinations(range(n), r)]
names = ['t2/T', 'tau1^(2)/T', 'tau1^(4)/T', 'tau1^(5)/T', 't2/tau0', 'tau1^(2)/tau0', 'tau1^(4)/tau0', 'tau1^(5)/tau0', 'd(M/2)2e^.5', 'd(M ln2)*4', 'd(2M)2e^2', 'T/(2h)', 'T/(4M)']
def vals(b, a):
    pi = np.exp(b-b.max()); pi /= pi.sum(); c = np.zeros((n, n)); iu = np.triu_indices(n, 1); c[iu] = np.exp(a); c += c.T
    rt = np.sqrt(pi); Mx = np.diag(c.sum(1)/pi) - c/np.outer(rt, rt); lam, U = np.linalg.eigh(Mx)
    lam = lam[1:]; F = U[:, 1:]/rt[:, None]; G = (F/lam) @ F.T; g = np.diag(G)
    R = g[:, None]+g[None, :]-2*G; T = R.max(); M = g.max(); tau0 = (1/lam).sum(); H = g[None, :]-G        # H[x,y] = E_x H_y
    t4 = max((pi*np.abs(H[i]-H[k])).sum() for i in range(n) for k in range(i))
    Q = c/pi[:, None]; Q -= np.diag(Q.sum(1)); t5 = 0.
    for A in sets:
        B = np.setdiff1d(np.arange(n), A); hA = np.linalg.solve(-Q[np.ix_(B, B)], np.ones(len(B))); t5 = max(t5, pi[A].sum()*hA.max())
    def d(t): return (np.abs((F*np.exp(-lam*t)) @ F.T)*pi[None, :]).sum(1).max()/2
    return np.array([4/lam[0]/T, 4*(-G).max()/T, 2*t4/T, 4*t5/T, 1/lam[0]/tau0, (-G).max()/tau0, t4/2/tau0, t5/tau0, d(M/2)*2*np.exp(.5), d(M*np.log(2))*4, d(2*M)*2*np.exp(2), T/2/H.max(), T/4/M])
best = np.zeros(len(names))
while time.time()-t0 < secs:
    sc = rng.uniform(.3, 2.8); b = rng.normal(0, sc*.8, n); a = rng.normal(0, sc*1.4, n*(n-1)//2); cur = vals(b, a); cnt += 1; o = rng.integers(len(names)); st = 1.
    best = np.maximum(best, cur)
    for it in range(120):
        b2, a2 = b.copy(), a.copy()
        if rng.random() < .5: b2[rng.integers(n)] += rng.normal(0, st)
        else: a2[rng.integers(len(a))] += rng.normal(0, st)
        if np.ptp(b2) > 11 or np.ptp(a2) > 13: continue
        new = vals(b2, a2); cnt += 1; best = np.maximum(best, new)
        if new[o] > cur[o]: b, a, cur = b2, a2, new
        else: st = max(st*.97, .02)
print('n', n, 'chains', cnt, '(each ratio is scaled so that the claim is <= 1)'); print('   ', '  '.join('%s %.6f' % (k, v) for k, v in zip(names, best)))
