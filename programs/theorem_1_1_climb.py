# Climb over reversible chains: is s(x tau_0) or dbar(x tau_0) ever above max_{k<=n-1} S_k(x)?   usage: theorem_1_1_climb.py seed n x seconds
import sys, random, time
from mpmath import mp, mpf, matrix, exp, sqrt, eigsy
mp.dps = 34
seed, n, x, secs = int(sys.argv[1]), int(sys.argv[2]), mpf(sys.argv[3]), float(sys.argv[4])
random.seed(seed*1000003 + n*101 + int(1000*float(x)))
def S(k, x):
    y = k*x; t = mpf(1); s = mpf(1)
    for j in range(1, k): t = t*y/j; s += t
    return exp(-y)*s
bound = max(S(k, x) for k in range(1, n))
E = [(i, j) for i in range(n) for j in range(i)]
def value(p):
    b, a = p[:n], p[n:]
    w = [exp(mpf(v)) for v in b]; tot = sum(w); pi = [v/tot for v in w]
    c = matrix(n, n)
    for (i, j), v in zip(E, a): c[i, j] = c[j, i] = exp(mpf(v))
    rt = [sqrt(v) for v in pi]; M = matrix(n, n)          # M = -D^{1/2} Q D^{-1/2}
    for i in range(n):
        M[i, i] = sum(c[i, j] for j in range(n) if j != i)/pi[i]
        for j in range(n):
            if j != i: M[i, j] = -c[i, j]/(rt[i]*rt[j])
    lam, U = eigsy(M)
    L = sorted(range(n), key=lambda r: lam[r]); z = L[0]
    tau0 = sum(1/lam[r] for r in L[1:]); t = x*tau0
    f = [mpf(0) if r == z else exp(-lam[r]*t) for r in range(n)]
    # P_t(i,j) = pi_j + sum_{r != z} f_r U_ir U_jr rt_j/rt_i
    R = [[sum(f[r]*U[i, r]*U[j, r] for r in range(n))*rt[j]/rt[i] for j in range(n)] for i in range(n)]
    s = max(-R[i][j]/pi[j] for i in range(n) for j in range(n))
    d = max(sum(abs(R[i][k]-R[j][k]) for k in range(n))/2 for i in range(n) for j in range(i))
    return s, d
best = [mpf(0), mpf(0)]; ev = 0; t0 = time.time(); worst = mpf('-inf')
for obj in (0, 1):
    end = t0 + secs*(obj+1)/2
    while time.time() < end:
        kind = random.random()
        p = [random.gauss(0, 4) for _ in range(n)] + [random.gauss(0, 4) for _ in E]
        if kind < .6:                                      # start near a path with a drift
            g = random.uniform(1, 9)
            p = [g*i for i in range(n)] + [(g*j if i == j+1 else -30 - 5*random.random()) for (i, j) in E]
        cur = value(p); ev += 1; step = 2.0; stall = 0
        while time.time() < end and stall < 60:
            q = p[:]
            for _ in range(random.choice([1, 1, 2, 3])): q[random.randrange(len(q))] += random.gauss(0, step)
            if max(abs(v) for v in q) > 60: stall += 1; continue
            v = value(q); ev += 1; worst = max(worst, max(v)-bound)
            if v[obj] > cur[obj]: p, cur, stall = q, v, 0
            else:
                stall += 1
                if stall % 20 == 0: step *= .5
        best[0] = max(best[0], cur[0]); best[1] = max(best[1], cur[1])
print('n=%d x=%s seed=%d evals=%d bound=%s best s=%s best dbar=%s largest excess=%s' % (n, sys.argv[3], seed, ev, mp.nstr(bound, 9), mp.nstr(best[0], 9), mp.nstr(best[1], 9), mp.nstr(worst, 3)))
