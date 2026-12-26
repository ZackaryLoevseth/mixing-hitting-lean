# The ranges of t in Theorems 1.5 and 1.6 are exact: path a - b - z with masses p-delta, delta, 1-p and resistances theta*T, (1-theta)*T.
# Compares the true ratio (distance / two-state bound) - 1 with the first-order formula, in 60 digits.
from mpmath import mp, mpf, matrix, eigsy, exp, sqrt, findroot, nstr
mp.dps = 60
def chain(p, th, de):
    pi = [p-de, de, 1-p]; r1, r2 = th, 1-th; c1, c2 = 1/r1, 1/r2          # T = 1
    A = matrix(3, 3); L = [[c1, -c1, 0], [-c1, c1+c2, -c2], [0, -c2, c2]]
    for i in range(3):
        for j in range(3): A[i, j] = L[i][j]/sqrt(pi[i]*pi[j])
    lam, U = eigsy(A); idx = sorted(range(3), key=lambda k: lam[k]); lam = [lam[k] for k in idx][1:]
    f = [[U[i, k]/sqrt(pi[i]) for i in range(3)] for k in idx][1:]
    G = lambda x, y: sum(f[j][x]*f[j][y]/lam[j] for j in range(2))
    T = max(G(x, x)+G(y, y)-2*G(x, y) for x in range(3) for y in range(3)); h = max(G(y, y)-G(x, y) for x in range(3) for y in range(3)); M = max(G(y, y) for y in range(3))
    def P(t, x, y): return pi[y]*(1+sum(exp(-lam[j]*t)*f[j][x]*f[j][y] for j in range(2)))
    d = lambda t: max(sum(abs(P(t, x, y)-pi[y]) for y in range(3))/2 for x in range(3))
    db = lambda t: max(sum(abs(P(t, x, y)-P(t, w, y)) for y in range(3))/2 for x in range(3) for w in range(3))
    s = lambda t: max(1-P(t, x, y)/pi[y] for x in range(3) for y in range(3))
    return T, h, M, d, db, s
def bis(f, a, b):
    a, b = mpf(a), mpf(b)
    for _ in range(220):
        m = (a+b)/2
        if f(m) < 0: a = m
        else: b = m
    return a
de = mpf(10)**-9
print('case  x/x0      p         theta     (ratio-1)/delta   first-order formula')
for fr in ('0.05', '0.5', '0.9', '0.99', '0.999'):
    fr = mpf(fr)
    # M
    x = fr/2; p = bis(lambda q: q*q/(1-q)-x, 0, .5); lt = p; th = min(mpf(1)/2, (1-2*lt)/2)
    T, h, M, d, db, s = chain(p, th, de); r = d(x*M)/((1-p)*exp(-(1-p)*x/p)); F = th/(p*(1-p))*((1-th)-lt*(2-th)); print('M  ', nstr(fr, 4), nstr(p, 8), nstr(th, 5), nstr((r-1)/de, 10), nstr(F, 10))
    # h
    x = fr*(sqrt(5)-2); p = bis(lambda q: q*q/(1-q)-x, 0, .5); lt = p/(1-p); th = min(mpf(1)/2, (1-lt*(2-p))/2)
    T, h, M, d, db, s = chain(p, th, de); r = d(x*h)/((1-p)*exp(-x/p)); F = th/(p*(1-p))*((1-th)-lt*(2-p-th)); print('h  ', nstr(fr, 4), nstr(p, 8), nstr(th, 5), nstr((r-1)/de, 10), nstr(F, 10))
    # T
    x = fr*(2-sqrt(2))/4; p = bis(lambda q: q*q*(1-q)/(1-2*q)-x, 0, mpf('.4999')); lt = p/(1-2*p); th = min(mpf(1)/2, (1-2*(1-p)*lt)/2)
    T, h, M, d, db, s = chain(p, th, de); r = d(x*T)/((1-p)*exp(-x/(p*(1-p)))); F = th/(p*(1-p))*((1-th)-lt*(2*(1-p)-th)); print('T  ', nstr(fr, 4), nstr(p, 8), nstr(th, 5), nstr((r-1)/de, 10), nstr(F, 10))
    # s
    x = fr/4; p = mpf(1)/2; lt = 4*x; th = mpf(1)/2
    T, h, M, d, db, s = chain(p, th, de); r = s(x*T)/exp(-4*x); F = 4*th*(1-th)*(1-lt); print('s  ', nstr(fr, 4), nstr(p, 8), nstr(th, 5), nstr((r-1)/de, 10), nstr(F, 10))
    # dbar
    x = fr/8; lt = 4*x; th = (1-2*lt)/4
    T, h, M, d, db, s = chain(p, th, de); r = db(x*T)/exp(-4*x); F = 4*th*((mpf(1)/2-th)-lt*(1-th)); print('db ', nstr(fr, 4), nstr(p, 8), nstr(th, 5), nstr((r-1)/de, 10), nstr(F, 10))
