# Checks the formulas in the short proof of Micchelli and Willoughby's theorem: p_k(A) entries as divided differences.
import numpy as np, sys
from mpmath import mp, mpf, matrix, eigsy, eye, nstr
mp.dps = 60; rng = np.random.default_rng(5)
def eig(A):
    lam = eigsy(A, eigvals_only=True); return sorted([lam[i] for i in range(len(lam))])
def dd(f, pts):      # divided difference of a function at distinct points
    v = [f(t) for t in pts]
    for r in range(1, len(pts)): v = [(v[i+1]-v[i])/(pts[i+r]-pts[i]) for i in range(len(v)-1)]
    return v[0]
def prod(it):
    r = mpf(1)
    for z in it: r *= z
    return r
worst = mpf(0); mn = mpf(10); mndd = mpf(10); N = 0
for trial in range(400):
    n = int(rng.integers(2, 7)); X = np.exp(rng.normal(0, 2, (n, n)))*(rng.random((n, n)) < .7); X = (X+X.T)/2
    A = matrix(n, n)
    for i in range(n):
        for j in range(n): A[i, j] = mpf(float(X[i, j]))
    th = eig(A)
    if min(th[i+1]-th[i] for i in range(n-1)) < mpf(10)**-8: continue
    B = A[:n-1, :n-1]; b = A[:n-1, n-1]; nu = eig(B) if n > 2 else [B[0, 0]]
    P = eye(n)
    for k in range(0, n):
        if k > 0: P = P*(A-th[k-1]*eye(n))
        pts = th[k:]
        mn = min(mn, min(P[i, j] for i in range(n) for j in range(n))/(1+max(abs(P[i, j]) for i in range(n) for j in range(n))))
        e = abs(P[n-1, n-1]-dd(lambda t: prod(t-v for v in nu), pts))
        q = eye(n-1); s = matrix(n-1, 1)
        for j in range(n-1):
            c = dd(lambda t: prod(t-nu[i] for i in range(j+1, n-1)), pts); mndd = min(mndd, c); s += c*(q*b); q = q*(B-nu[j]*eye(n-1))
        e = max([e]+[abs(P[i, n-1]-s[i]) for i in range(n-1)]); worst = max(worst, e/(1+max(abs(th[0]), abs(th[-1]))**k)); N += 1
print('cases', N, 'largest error of the formulas', nstr(worst, 3), 'smallest entry (scaled)', nstr(mn, 3), 'smallest divided difference', nstr(mndd, 3))
