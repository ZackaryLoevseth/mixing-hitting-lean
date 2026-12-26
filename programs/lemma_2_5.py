# The formulas in the proof of Lemma 2.5: the family S = a E + b Gamma_k, a + k b = 1, 0 < a < 1/(k+1).  40 digits.   usage: lemma_2_5.py seed seconds
from mpmath import mp, mpf, exp, quad, factorial, matrix, expm, nstr, gammainc
import random, sys, time
mp.dps = 40; random.seed(int(sys.argv[1])); t0 = time.time(); secs = float(sys.argv[2])
def chainE(rates, x):   # density of the hypoexponential law with these rates, its derivative, tail
    n = len(rates); A = matrix(n, n)
    for i in range(n):
        A[i, i] = -rates[i]
        if i+1 < n: A[i, i+1] = rates[i]
    E = expm(A*x, method='taylor'); row = [E[0, j] for j in range(n)]
    f = rates[-1]*row[-1]; df = rates[-1]*((rates[-2]*row[-2] if n > 1 else 0)-rates[-1]*row[-1]); return f, df, sum(row)
def mom(k, x, c):       # mean and variance of the density z (x-z)^(k-1) e^{-cz} on (0,x)
    w = lambda z: z*(x-z)**(k-1)*exp(-c*z)
    pts = [0, x/8, x/4, x/2, x]; m0 = quad(w, pts); m1 = quad(lambda z: z*w(z), pts); m2 = quad(lambda z: z*z*w(z), pts); return m1/m0, m2/m0-(m1/m0)**2
S = lambda k, x: gammainc(k, k*x)/factorial(k-1)
N = 0; bad = []; e = [mpf(0)]*4
while time.time()-t0 < secs:
    k = random.randint(1, 7); a = mpf(random.random())/(k+1); b = (1-a)/k; x = mpf(random.uniform(.3, 2.2)) if random.random() < .5 else 1+mpf(random.random())/(k+1)
    T = lambda a: chainE([1/a]+[k/(1-a)]*k, x)[2]; h = mpf(10)**(-12)*a
    dT = (T(a+h)-T(a-h))/(2*h); f, df, _ = chainE([1/a]*2+[1/b]*(k+1), x); e[0] = max(e[0], abs(dT-(b-a)*df)/(abs(dT)+mpf(10)**-20))
    c = 1/a-1/b; mu, var = mom(k, x, c); W = mu-(x-1+a)
    I = exp(-x/b)/(a**2*b**(k+2)*factorial(k))*quad(lambda z: z*(x-z)**(k-1)*(1-a-x+z)*exp(-c*z), [0, x/8, x/4, x/2, x]); e[1] = max(e[1], abs(I-df)/(abs(df)+mpf(10)**-20))
    e[2] = max(e[2], abs(((k+2)*mu-2*x)/c+mu*(x-mu)-var)/var)
    if T(a) > max(S(k, x), S(k+1, x))+mpf(10)**-25: bad.append((k, nstr(a, 8), nstr(x, 8)))
    # zero of W in x for this a (= mode of a Gamma_2 + b Gamma_{k+1}); there Var = (1-a)^2 (x-1-a)/(1-(k+1)a), and mode > 1 + psi(a)
    if N % 8 == 0:
        lo, hi = mpf('.5'), mpf(2)
        for _ in range(60):
            m = (lo+hi)/2
            if chainE([1/a]*2+[1/b]*(k+1), m)[1] > 0: lo = m
            else: hi = m
        X = lo; mu, var = mom(k, X, c); v2 = (1-a)**2*(X-1-a)/(1-(k+1)*a); e[3] = max(e[3], abs(v2-var)/var); psi = a*(1-a)/((1-a)**2+k*a*a)
        if not X > 1+psi: bad.append(('mode', k, nstr(a, 8), nstr(X-1-psi, 5)))
    N += 1
print('seed', sys.argv[1], 'cases', N, 'bad', len(bad), bad[:4], 'errors: dT %s  u\' %s  var %s  var at mode %s' % tuple(nstr(v, 3) for v in e))
