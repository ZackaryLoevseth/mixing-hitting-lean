# the constants at level 1/4 (and general checks of the algebra in the h-proof) with 40 digits
from mpmath import mp, mpf, log, exp, sqrt, findroot, diff
mp.dps = 40
def cT(e): 
    f = lambda p: p*(1-p)*log((1-p)/e); p = findroot(lambda p: diff(f, p), mpf('0.335')); return p, f(p)
def ch(e):
    f = lambda p: p*log((1-p)/e); p = findroot(lambda p: diff(f, p), mpf('0.445')); return p, f(p)
print('T: p, C(1/4) =', cT(mpf(1)/4)); print('h: p, C(1/4) =', ch(mpf(1)/4)); print('ln2', log(2), ' ln4', log(4))
print('levels: T', exp(-1/sqrt(2))/sqrt(2), ' h', (sqrt(5)-1)/2*exp(-(sqrt(5)-1)/2), ' M', exp(-mpf(1)/2)/2)
# identity P(v) = (v-1) C(v)
import sympy as sp
r, v = sp.symbols('r v', positive=True); p = 1-r; ka = r*(2*r-1)/p; N = 2*r*v+ka; D = (1+r)*v**2-p+ka
P = r**2*D - r*(1+r)*v*N + p*v*N*D
c4, c3, c2, c1, c0 = 2*r*p*(1+r), r*(2*r-1)*(1+r), -r*p*(r+2), -ka, r**2*(r**2+r-1)/p
print('P coefficients ok:', sp.simplify(sp.expand(P) - (c4*v**4+c3*v**3+c2*v**2+c1*v+c0)) == 0)
C = c4*v**3+(c4+c3)*v**2+(c4+c3+c2)*v+(c4+c3+c2+c1)
print('P=(v-1)C:', sp.simplify(sp.expand((v-1)*C) - sp.expand(P)) == 0, ' c4+c3+c2 =', sp.factor(c4+c3+c2), '  constant term =', sp.factor(sp.simplify(c4+c3+c2+c1)))
# E(mu,b) at mu=r
b, mu = sp.symbols('b mu'); eta = r*(2*r-1)/(1-r)**2; th = 1-eta; om = th*mu+eta*b
E = om**2-(1+r)*mu*om+r**2/(1-r)*b*(1-b)
print('E(r,b)+(r^2/(1-r)-eta^2)(b-r)^2 =', sp.simplify(E.subs(mu, r)+(r**2/(1-r)-eta**2)*(b-r)**2))
print('eta^2(1-r)/r^2 =', sp.factor(eta**2*(1-r)/r**2))
