# Theorem 1.1: is s(t) <= P(sum_j E_j/lambda_j > t)?  Random reversible chains with 2 to 6 states, five times each, 50 digits.
# Also prints the largest dbar(c tau_0) with c = t_4/4.   usage: theorem_1_1.py seed   (runs for 48 seconds)
import sys, time, random
from mpmath import mp, mpf, matrix, eigsy, exp, diag, expm
mp.dps=50; seed=int(sys.argv[1]); random.seed(seed); T0=time.time(); N=0; viol=0; worst=mpf(-10); wi=None; br=(mpf(0),None)
X0=mpf('1.08799817195058537753352271763')
def lap(p,c):
    n=len(p); L=matrix(n,n)
    for i in range(n):
        L[i,i]=sum(c[i][j] for j in range(n) if j!=i)/p[i]
        for j in range(n):
            if j!=i: L[i,j]=-c[i][j]/mp.sqrt(p[i]*p[j])
    return L
def tail(l,t):   # P(sum E_j/l_j > t), stable: pure birth forward by uniformisation through expm of a small upper-triangular matrix
    n=len(l); A=matrix(n,n)
    for i in range(n):
        A[i,i]=-l[i]
        if i+1<n: A[i,i+1]=l[i]
    E=expm(A*t,method='taylor'); return sum(E[0,j] for j in range(n))
while time.time()-T0<48:
    n=random.randint(2,6); k=random.randint(0,3); c=[[mpf(0)]*n for _ in range(n)]; p=[mp.exp(random.gauss(0,random.choice([0.2,1,4,8]))) for _ in range(n)]
    if k==0:
        for i in range(n):
            for j in range(i): c[i][j]=c[j][i]=mp.exp(random.gauss(0,random.choice([0.5,2,6])))
    elif k==1:
        for i in range(1,n): j=random.randrange(i); c[i][j]=c[j][i]=mp.exp(random.gauss(0,random.choice([0.2,2,6])))
    else:
        e=mpf(10)**(-random.uniform(0.3,8)); p=[e**i for i in range(n)]
        for i in range(n-1): c[i][i+1]=c[i+1][i]=p[i+1]*mp.exp(random.gauss(0,random.choice([0.0,0.05,0.3,1])))
    s=sum(p); p=[x/s for x in p]
    w,V=eigsy(lap(p,c)); w=sorted([(w[i],i) for i in range(n)]); l=[a for a,_ in w[1:]]
    if l[0]<=mpf(10)**(-35)*l[-1]: continue
    tau0=sum(1/a for a in l); N+=1
    for f in (mpf('0.5'),mpf(1),X0,mpf('1.6'),mpf('2.5')):
        t=f*tau0; P=[[sum(V[i,q]*V[j,q]*exp(-max(a,0)*t) for a,q in w)/mp.sqrt(p[i]*p[j]) for j in range(n)] for i in range(n)]
        sep=1-min(min(r) for r in P); b=tail(l[::-1],t); g=sep-b
        if g>worst: worst=g; wi=(n,k,mp.nstr(f,5),mp.nstr(sep,12),mp.nstr(b,12))
        if g>mpf(10)**(-15): viol+=1
        if f==X0:
            db=max(sum(abs(P[i][z]-P[j][z])*p[z] for z in range(n))/2 for i in range(n) for j in range(i))
            if db>br[0]: br=(db,(n,k,mp.nstr(sep,12)))
print('seed',seed,'chains',N,'violations',viol,'max sep-bound',mp.nstr(worst,5),wi,'| largest dbar at x0*tau0:',mp.nstr(br[0],12),br[1],'(1/e=0.367879441171)')
