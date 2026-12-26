# The chains of Section 3: n states, k of them on the path, rates 1 / delta, extra states with rate R
from mpmath import mp, mpf, matrix, exp, sqrt, eigsy
mp.dps = 60
def S(k, x):
    y = k*x; t = mpf(1); s = mpf(1)
    for j in range(1, k): t = t*y/j; s += t
    return exp(-y)*s
def chain(n, k, dl, R, x):
    pi = [mpf(1)]
    for i in range(1, k+1): pi.append(pi[-1]*dl)
    for i in range(k+1, n): pi.append(dl/R)
    tot = sum(pi); pi = [v/tot for v in pi]
    Q = matrix(n, n)
    for i in range(1, k+1): Q[i, i-1] = 1; Q[i-1, i] = dl
    for i in range(k+1, n): Q[i, 0] = R; Q[0, i] = dl
    for i in range(n): Q[i, i] = -sum(Q[i, j] for j in range(n) if j != i)
    rt = [sqrt(v) for v in pi]; M = matrix(n, n)
    for i in range(n):
        for j in range(n): M[i, j] = -Q[i, j]*rt[i]/rt[j]
    M = (M + M.T)/2
    lam, U = eigsy(M); L = sorted(range(n), key=lambda r: lam[r]); z = L[0]
    t0 = sum(1/lam[r] for r in L[1:]); t = x*t0
    Rm = [[sum(exp(-lam[r]*t)*U[i, r]*U[j, r] for r in range(n) if r != z)*rt[j]/rt[i] for j in range(n)] for i in range(n)]
    d = max(sum(abs(v) for v in row)/2 for row in Rm)
    db = max(sum(abs(Rm[i][l]-Rm[j][l]) for l in range(n))/2 for i in range(n) for j in range(i))
    s = max(-Rm[i][j]/pi[j] for i in range(n) for j in range(n))
    return t0, d, db, s
for n, k, x in [(3, 2, '1.2'), (5, 4, '1.087998171950585'), (6, 3, '1.12'), (6, 1, '1.4'), (7, 4, '1.088'), (4, 3, '0.9'), (5, 1, '2')]:
    x = mpf(x); b = max(S(j, x) for j in range(1, n))
    for dl, R in [('1e-4', 100), ('1e-8', 10**6)]:
        t0, d, db, s = chain(n, k, mpf(dl), mpf(R), x)
        print(n, k, mp.nstr(x, 6), 'delta', dl, 'tau0', mp.nstr(t0, 8), 'd', mp.nstr(d, 8), 'dbar', mp.nstr(db, 8), 's', mp.nstr(s, 8), ' S_k', mp.nstr(S(k, x), 8), ' max', mp.nstr(b, 8), 'ok' if d <= db <= s <= b else 'VIOLATION')
