# The numbers in Section 4 and the comparisons behind them: S_k(x) = P(Gamma_k > k x) = exp(-kx) * sum_{j<k} (kx)^j / j!
from mpmath import mp, mpf, iv, findroot, exp, factorial, log
mp.dps = 50
iv.dps = 50
def S(k, x):
    y = k*x; term = mpf(1); s = mpf(1)
    for j in range(1, k):
        term = term*y/j; s += term
    return exp(-y)*s
def Siv(k, x):                       # the same in interval arithmetic
    y = k*x; term = iv.mpf(1); s = iv.mpf(1)
    for j in range(1, k):
        term = term*y/j; s += term
    return iv.exp(-y)*s
def quant(k, eps):                   # q_k(eps)/k by bisection
    lo, hi = mpf('0.01'), mpf(50)
    for _ in range(190):
        m = (lo+hi)/2
        if S(k, m) > eps: lo = m
        else: hi = m
    return (lo+hi)/2
def cross(k):                        # x_k: S_{k+1}(x) = S_k(x), x in (1, (k+2)/(k+1))
    lo, hi = mpf(1), mpf(k+2)/(k+1)
    assert S(k+1, lo) > S(k, lo) and S(k+1, hi) < S(k, hi)
    for _ in range(170):
        m = (lo+hi)/2
        if S(k+1, m) > S(k, m): lo = m
        else: hi = m
    return (lo+hi)/2
e1 = exp(-1)
C = quant(4, e1)
print('C* = t_4/4 =', mp.nstr(C, 30))
print('k   t_k/k          S_k(C*)        x_k           S_k(x_k)')
for k in range(1, 13):
    xk = cross(k)
    print('%2d  %s  %s  %s  %s' % (k, mp.nstr(quant(k, e1), 11), mp.nstr(S(k, C), 11), mp.nstr(xk, 11), mp.nstr(S(k, xk), 11)))
# certified: 1.0879981719 < C* < 1.0879981720 and S_k < 1/e there for the other k <= 11
a, b = iv.mpf('1.0879981719'), iv.mpf('1.0879981720'); one = iv.exp(iv.mpf(-1))
assert Siv(4, a).a > one.b and Siv(4, b).b < one.a
for k in range(1, 12):
    if k != 4: assert Siv(k, a).b < one.a, k
print('interval check: C* in (1.0879981719, 1.0879981720); S_k(C*) < 1/e for k = 1..11 except 4: ok')
# monotone step used for k >= 11, and in general at x = (k+2)/(k+1)
bad = [k for k in range(1, 601) if not S(k+1, mpf(k+2)/(k+1)) < S(k, mpf(k+2)/(k+1))]
print('S_{k+1} < S_k at x = (k+2)/(k+1) for k = 1..600, failures:', bad)
bad = [k for k in range(11, 601) if not S(k+1, C) < S(k, C)]
print('S_{k+1}(C*) < S_k(C*) for k = 11..600, failures:', bad)
xs = [cross(k) for k in range(1, 61)]
print('x_k strictly decreasing for k <= 60:', all(xs[i+1] < xs[i] for i in range(59)))
x1 = cross(1); print('x_1 =', mp.nstr(x1, 15), ' exp(-x_1) =', mp.nstr(exp(-x1), 15), ' e^x-1-2x =', mp.nstr(exp(x1)-1-2*x1, 3))
for eps in ['0.5', '0.45', '0.4', '0.36787944117144232159552377016146', '0.35', '0.3', '0.29', '0.25', '0.1']:
    v = [(quant(k, mpf(eps)), k) for k in range(1, 60)]
    m = max(v); print('eps', eps[:8], 'max q_k/k =', mp.nstr(m[0], 10), 'at k =', m[1], '  ln(1/eps) =', mp.nstr(-log(mpf(eps)), 10))
