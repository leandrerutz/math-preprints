from fractions import Fraction as F
from itertools import combinations as choose, product
from math import comb, prod

def mul(a,b,h):
    return [sum(a[i]*b[j-i] for i in range(j+1)
                if i < len(a) and j-i < len(b)) for j in range(h+1)]

def poly(roots):
    p=[1]
    for b in roots:
        p=mul(p,[-b,1],len(p))
    return p

def val(p,z):
    return sum(c*z**i for i,c in enumerate(p))

def der(p,z):
    return sum(i*c*z**(i-1) for i,c in enumerate(p) if i)

# §6. C_s/Q derivative. In the proposed formula,
# (-1)^(s-1) Q(0) e_{s-1}(1/b without a) = -b_a [z^(s-1)] Q_a.
# §7. Also test common signs at vanishing coefficients.
dchecks = signchecks = 0
for l in range(2,8):
    for roots in choose((-5,-4,-3,-2,-1,1,2,3,4,5),l):
        Q=poly(roots)
        Qa=[poly([b for b in roots if b!=a]) for a in roots]
        for s in range(1,l+1):
            C=Q[:s]
            for z in [F(-13,2),F(1,2),F(13,2)]:
                q=val(Q,z)
                lhs=der(C,z)*q-der(Q,z)*val(C,z)
                rhs=-z**(s-1)*q*sum(a*qa[s-1]/(a-z) for a,qa in zip(roots,Qa))
                assert lhs==rhs
                dchecks+=1
            if Q[s-1]==0:
                coeff=[qa[s-1] for qa in Qa]
                assert min(coeff)>0 or max(coeff)<0
                assert sum(a*c for a,c in zip(roots,coeff))==0
                signchecks+=1
print("Truncation derivative and common signs",dchecks,signchecks)

# Check the arithmetic implications using the initial moment bounds.
exterior=interior=0
for q in range(3,401):
    for g,h in product(range(8),repeat=2):
        if min(g,h): continue
        p=q+g
        for delta in [0,1]:
            if (h+q)%2==0: continue
            s=(h+q-1-2*delta)//2
            if s<=0: continue
            for e in range(4):
                for D in range(1,5):
                    if D==1 and e<=1: continue
                    lo=max(2*p+5,2*p+2*s+1,14-e)
                    hi=3*q-3*e-2*D+2*delta+3
                    for m in range(lo,hi+1):
                        n=m+e
                        J=(n-q-2)//2
                        assert q-e>=J+D-delta
                        assert delta==1 and (e,D) in ((0,2),(0,3),(1,2))
                        assert n-q-(3+e)*(D-1)>=m//D
                        if q-e-J+2-D>=2:
                            assert (e,D,p,J)==(0,2,q,q-2)
                            assert m in (3*q-2,3*q-1)
                            assert m<2*p+2*s+3
                        exterior+=1
                if delta: continue
                lo=max(2*p+5,2*p+2*s,14-e)
                for m in range(lo,3*q-3*e+2):
                    n=m+e
                    J=(n-q-2)//2
                    j=n-2*p-2*s
                    assert e==0 and 0<=j<=2
                    assert 3*q-1<=n<=3*q+1
                    assert J==q-1-(n==3*q-1)
                    if n==3*q-1:
                        assert j==0 and p==q==2*s+1 and J==2*s-1
                    interior+=1
print("Exterior and interior size tuples",exterior,interior)

# §§8-9. Directly evaluate the Taylor coefficient that gives each residue.
def res(poles,mults,u,K,i):
    a=poles[i]
    h=mults[i]-1
    v=[comb(K,j)*(a-u)**(K-j) for j in range(min(h,K)+1)]
    for j,(b,m) in enumerate(zip(poles,mults)):
        if j==i: continue
        w=[F((-1)**k*comb(m+k-1,k),(a-b)**(m+k)) for k in range(h+1)]
        v=mul(v,w,h)
    return v[h]

prim=local=0
for poles in [(-2,3),(-1,0,3),(-3,1,2,4)]:
    r=len(poles)
    for mults in product(range(1,5),repeat=r):
        B=sum(mults)
        for u in range(-4,6):
            if u not in poles:
                for K in range(B-1):
                    if all(res(poles,mults,u,K,i)==0 for i in range(r)):
                        assert r==2 and K>0 and poles[0]<u<poles[1]
                    prim+=1
            if r<=3:
                for K in range(B,B+6):
                    assert any(res(poles,mults,u,K,i) for i in range(r))
                    local+=1
for a,b in product(range(2,20),repeat=2):
    mu=F(a-1,a+b-2)
    assert res((0,1),(a,b),mu,1,0)==res((0,1),(a,b),mu,1,1)==0
print("Primitive, local, two-level linear numerator",prim,local,18**2)
# §9. Integer level divisibility obstruction.
for delta in [2,3]:
    for L in choose(range(2*delta+1),4):
        assert any(prod(b-a for a,b in choose(T,2))%(delta**2)
                   for T in choose(L,3))

# §10. Direct Taylor truncation of Q0=(z-a)^u (z-b)^(l-u)
# shifted to a=0, b=D.
tel=0
for s in range(2,41):
    for l in [3*s,3*s+1]:
        for u in range(s):
            for D in [-2,-1,1,2]:
                C=sum(comb(l-u,k-u)*(-D)**(l-k)*D**k for k in range(u,s))
                rhs= -D**s*comb(l-u-1,s-1-u)*(-D)**(l-s)
                assert C==rhs and C!=0
                tel+=1
print("Taylor telescoping checks",tel)
