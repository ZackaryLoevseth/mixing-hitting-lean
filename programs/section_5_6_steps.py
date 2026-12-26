# Every displayed step of the proofs in Sections 5 and 6, checked on random chains (random sets A, random times)
# usage: section_5_6_steps.py seed seconds
import numpy as np, sys, time, sympy as sp
seed, secs = int(sys.argv[1]), float(sys.argv[2]); rng = np.random.default_rng(seed); t0 = time.time(); cnt = {}; worst = {}
def chk(name, slack, scale):
    cnt[name] = cnt.get(name, 0)+1; v = slack/scale; worst[name] = min(worst.get(name, 9), v)
phi = (5**.5-1)/2
while time.time()-t0 < secs:
    n = int(rng.integers(2, 7)); sc = rng.uniform(.2, 2.2); pi = np.exp(rng.normal(0, sc*.7, n)); pi /= pi.sum(); c = np.zeros((n, n)); iu = np.triu_indices(n, 1); c[iu] = np.exp(rng.normal(0, sc*1.2, n*(n-1)//2)); c += c.T
    rt = np.sqrt(pi); L = np.diag(c.sum(1)/pi)-c/np.outer(rt, rt); lam, U = np.linalg.eigh(L); lam = lam[1:]; F = U[:, 1:]/rt[:, None]; G = (F/lam)@F.T; g0 = np.diag(G)
    R = g0[:, None]+g0[None, :]-2*G; T = R.max(); h = (g0[None, :]-G).max(); M = g0.max()
    chk('gap', (lam*T).min()-4, 4)
    # uniform distance
    t = h*np.exp(rng.uniform(-3, 1)); q = np.exp(-lam*t); kk = (F*F)@q; x = kk.argmax(); k = kk[x]; ph = F[x]
    if k > 1e-9:
        chk('u: (hq-(k+q)/lam)', (ph**2*(h*q-(k+q)/lam)).sum(), k*h); chk('u: exists j (h)', ((h*lam-1)*q).max()-k, k)
        chk('u: T sum', k*k*T-(ph**2*(k+q)**2/lam).sum(), k*k*T); chk('u: exists j (T)', (k*T*lam*q-(k+q)**2)[ph**2 > 1e-20].max(), k*k)
    # total variation
    for t, kind in ((T*rng.uniform((2-2**.5)/4, .6), 'T'), (h*rng.uniform(5**.5-2, .5), 'h')):
        A = rng.random(n) < .5
        if A.all() or not A.any(): continue
        if rng.random() < .7:                                    # often the best set for some x
            P = (F*np.exp(-lam*t))@F.T; xx = rng.integers(n); A = P[xx] > 0
            if A.all() or not A.any(): continue
        q = np.exp(-lam*t); a = pi[A].sum(); b = 1-a; cj = (pi*A)@F; g = a+F@(cj*q); m = g.max()-a; m1 = a-g.min(); c2 = cj**2
        if m < 1e-9: continue
        chk('sum c^2 = ab', 1e-9-abs(c2.sum()-a*b), 1)
        if kind == 'T':
            s1, s2, s3 = (c2*q).sum(), (c2*q*q).sum(), (c2*q*q*lam).sum()
            chk('(6.2)a', T*s3-(m+m1)**2, (m+m1)**2); chk('(6.2)b', m*m1-s2, s2); chk('(6.2)c', b*m1-s1, s1)
            al1, al2 = s1/(a*b), s2/(a*b); Q = al2/al1; a1 = a*al1**2/al2; la = -np.log(Q)/t
            chk('(6.3)c', a1*b*Q*Q*la-s3, s3); w = np.sqrt(la*T); p = (1-np.sqrt(max(0, 1-4/w**2)))/2; mu = m/Q; be = np.sqrt(a1*b)
            chk('mu<=beta sqrt', be*np.sqrt((1-p)/p)-mu, 1); chk('mu<=beta w-a', be*w-a1-mu, 1)
            K = 1-p if p >= 1-2**-.5 else (np.sqrt(1+w*w)-1)/2; chk('m<=K e', K*Q-m, m)
        else:
            tau = t/h; p = (-tau+np.sqrt(tau*tau+4*tau))/2; r = 1-p; qh = np.exp(-t/(p*h)); x = g.argmax(); ph = F[x]; H = G[x, x]-G[:, x]
            chk('line 1', b*h-b*G[x, x]-(cj*ph/lam).sum(), b*h); chk('line 2', m*h-m*G[x, x]-(cj*q*ph/lam).sum(), m*h)
            eta = r*(2*r-1)/p**2; th = 1-eta; s1 = th/((1+r)*h); s2 = eta*qh/((1+r)*h); ka = r*qh/((1+r)*np.sqrt(p*h)); al = s1*m+s2*b
            chk('(6.4)', al*h+(c2*(lam*q-s1*q-s2)**2/(4*al*lam)).sum()-m, m); chk('lemma 6.1', (2*ka*np.sqrt(lam)-np.abs(lam*q-s1*q-s2)).min(), ka*np.sqrt(1/h))
            chk('m<=alpha h+..', al*h+ka**2*a*b/al-m, m); mu = m/qh; om = th*mu+eta*b; chk('(6.6)', om**2-(1+r)*mu*om+r*r/p*b*(1-b), 1); chk('m<=r qhat', r*qh-m, r*qh)
print('counts', cnt); print('smallest relative slack', {k: float('%.2e' % v) for k, v in worst.items()})
if seed == 1:
    r, mu, b, v = sp.symbols('r mu b v', positive=True); p = 1-r; eta = r*(2*r-1)/p**2; th = 1-eta; om = th*mu+eta*b; Fm = om**2-(1+r)*mu*om+r**2/p*b*(1-b)
    print('dF/dmu', sp.simplify(sp.diff(Fm, mu)-(-2*th*(1+r-th)*mu+(2*th-1-r)*eta*b)) == 0, ' F(r,b)', sp.simplify(Fm.subs(mu, r)+(r**2/p-eta**2)*(b-r)**2) == 0)
    N = 2*r*v+p*eta; D = (1+r)*v**2-p+p*eta; Ph = sp.log(N)-sp.log(D)+(v**2-1)*p/r; C = 2*p*r*(1+r)*v**3+r*(1+r)*v**2+r*(r**2+2*r-1)*v+r**2*(1-r-r**2)/p
    print('Phi identity', sp.simplify(sp.together(r/2*N*D*sp.diff(Ph, v)-(v-1)*C)) == 0)
    rr = np.linspace(.5, phi, 801)[:, None]; pp = 1-rr; et = rr*(2*rr-1)/pp**2; V = np.sqrt(2*pp)*np.exp(np.linspace(0, 6, 4001))[None, :]
    print('min of (6.5) slack on a grid', (2*rr*V/pp-np.abs(((1+rr)*V**2/pp-(1-et))*np.exp(-(V**2-1)*pp/rr)-et)).min())
