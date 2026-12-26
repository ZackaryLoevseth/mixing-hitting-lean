# Discrete time: reversible P with nonnegative eigenvalues. Do the bounds for u, s, dbar, d hold for P^t at integers t with the hitting times of P?
# usage: discrete_time.py seed n seconds
import numpy as np, sys, time
seed, n, secs = int(sys.argv[1]), int(sys.argv[2]), float(sys.argv[3])
rng = np.random.default_rng(seed); t0 = time.time(); cnt = 0; W = dict(u=0, s=0, dbar=0, d=0)
p = np.linspace(1e-3, .5, 2001)
while time.time()-t0 < secs:
    sc = rng.uniform(.2, 2.5); pi = np.exp(rng.normal(0, sc*.6, n)); pi /= pi.sum(); c = np.zeros((n, n)); iu = np.triu_indices(n, 1); c[iu] = np.exp(rng.normal(0, sc, n*(n-1)//2)); c += c.T
    rt = np.sqrt(pi); L = np.diag(c.sum(1)/pi)-c/np.outer(rt, rt); lam, U = np.linalg.eigh(L); q = rng.uniform(.05, 1)/lam[-1]; q = min(q, 1/lam[-1])
    q = min(q, 1/np.max(np.diag(L)))                       # P = I + q Q stochastic, eigenvalues 1 - q lam >= 0
    lam = lam[1:]*q; be = np.clip(1-lam, 0, 1); F = U[:, 1:]/rt[:, None]; G = (F/lam)@F.T; g = np.diag(G)
    T = (g[:, None]+g[None, :]-2*G).max(); h = (g[None, :]-G).max(); M = g.max()
    for t in [1, 2, 3, 5, 8, 13, 30, 80]:
        cnt += 1; Z = (F*be**t)@F.T; PP = Z*pi[None, :]
        u = Z.diagonal().max(); s = (-Z).max(); d = np.abs(PP).sum(1).max()/2; db = max(np.abs(PP[i]-PP[k]).sum()/2 for i in range(n) for k in range(i))
        x = t/M; bu = (1/(np.e*x) if x < 1 else np.exp(-x)); x = t/h; bu = min(bu, np.exp(-1-x)/x if x < 1 else np.exp(-2*x)); x = t/T; p1 = ((1+2*x)-np.sqrt(1+4*x*x))/2; p1 = 2*x/(1+2*x+np.sqrt(1+4*x*x)); bu = min(bu, (1-p1)/p1*np.exp(-x/(p1*(1-p1))))
        W['u'] = max(W['u'], u/bu if bu > 1e-12 else 0)
        if t >= T/4 and np.exp(-4*t/T) > 1e-12: W['s'] = max(W['s'], s/np.exp(-4*t/T))
        if t >= T/8 and np.exp(-4*t/T) > 1e-12: W['dbar'] = max(W['dbar'], db/np.exp(-4*t/T))
        b = 9.
        if t >= M/2: b = min(b, .5*np.exp(-t/M))
        if t >= (5**.5-2)*h: b = min(b, 1.000001*((1-p)*np.exp(-t/(p*h))).max())
        if t >= (2-2**.5)/4*T: b = min(b, 1.000001*((1-p)*np.exp(-t/(p*(1-p)*T))).max())
        if b > 1e-12: W['d'] = max(W['d'], d/b)
print('n', n, 'chain-times', cnt, {k: round(float(v), 6) for k, v in W.items()})
