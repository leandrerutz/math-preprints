"""Walk moments from an unlabelled deck. Python 3, exact arithmetic.

Each card is independently relabelled and the deck permuted before recovery.
The original graph is used again only to check the answers.
"""
from collections import defaultdict, Counter
from fractions import Fraction as Q
from functools import lru_cache
from itertools import permutations, product
from math import prod
from random import Random

T = 23


def mul(a,b):
    return [sum(a[i]*b[s-i] for i in range(len(a)) if 0<=s-i<len(b))
            for s in range(len(a)+len(b)-1)]


def sub(a,b):
    return [x-y for x,y in zip(a,b)]


def chi(a):
    # Coefficients in increasing order by traces of integer powers.
    n=len(a)
    p=a
    traces=[0]
    h=[1]
    for k in range(1,n+1):
        traces.append(sum(p[i][i] for i in range(n)))
        z=-sum(h[k-j]*traces[j] for j in range(1,k+1))
        assert not z%k
        h.append(z//k)
        p=[[sum(p[i][l]*a[l][j] for l in range(n))
            for j in range(n)] for i in range(n)]
    return h[::-1]


def recover(deck):
    n=len(deck)
    pi=[chi(a) for a in deck]
    qi=[chi([[x-1 for x in row] for row in a]) for a in deck]
    def integral(f):
        return [Q(0)]+[Q(sum(u),j+1) for j,u in enumerate(zip(*f))]
    p,q=integral(pi),integral(qi)
    w=[sub(mul(a,q),mul(b,p)) for a,b in zip(pi,qi)]
    fs=[]
    for a in w:
        f=[Q(0)]*(n-1)+[Q(1)]
        for j in reversed(range(n-1)):
            k=j+n-1
            f[j]=(a[k]-mul(f,f)[k])/2
        fs.append(f)
    gap=2*sum(f[0] for f in fs)/(2-n)
    for f in fs:
        f[0]+=gap/2
    k=n-2
    p[0]=(mul(fs[0],fs[0])[k]-w[0][k]-gap*pi[0][k])/(pi[0][k]-qi[0][k])
    q[0]=p[0]+gap
    for a,b,f in zip(pi,qi,fs):
        assert mul(f,f)==sub(mul(a,q),mul(b,p))[:-1]
    def val(h):
        return sum(x*T**j for j,x in enumerate(h))
    return [val(f)/val(p) for f in fs]


def restrict(a,p):
    return tuple(tuple(a[i][j] for j in p) for i in p)


@lru_cache(maxsize=6000)
def inv(a):
    n=len(a)
    b=[[Q((i==j)*T-a[i][j]) for j in range(n)]
       +[Q(i==j) for j in range(n)] for i in range(n)]
    for i in range(n):
        b[i]=[x/b[i][i] for x in b[i]]
        for k in range(n):
            if k!=i:
                b[k]=[x-b[k][i]*y for x,y in zip(b[k],b[i])]
    return tuple(tuple(row[n:]) for row in b)


@lru_cache(maxsize=6000)
def walks(a):
    return tuple(map(sum,inv(a)))


def moments(deck):
    g=recover(deck)
    n=len(g)
    known=[defaultdict(Q) for i in range(n)]
    for card,x in zip(deck,g):
        for p in permutations(range(n-1)):
            known[n-1][restrict(card,p),(1,)*(n-1)]+=prod(g)/x
    layers=[None]*n
    for k in reversed(range(1,n)):
        layers[k]=list({a for a,e in known[k]})
        if k==1:
            break
        for child in layers[k]:
            h=restrict(child,range(k-1))
            gamma=walks(h)
            weight=1+sum(y*c for y,c in zip(gamma,child[-1]))
            known[k-1][h,(1,)*(k-1)]+=weight*known[k][child,(1,)*k]/(sum(g)-sum(gamma))
    extensions=defaultdict(list)
    for k in range(2,n):
        for a in layers[k]:
            extensions[restrict(a,range(k-1))].append(a)
    for excess in range(n-2):
        for k in range(1,n-1-excess):
            for (a,e),base in list(known[k].items()):
                if sum(e)!=k+excess:
                    continue
                rhs=[base]*k
                for c in extensions[a]:
                    v=known[k+1][c,e+(1,)]
                    for i in range(k):
                        rhs[i]+=c[i][-1]*v
                for i,row in enumerate(inv(a)):
                    u=tuple(e[j]+(i==j) for j in range(k))
                    result=sum(s*h for s,h in zip(row,rhs))
                    assert result==known[k].setdefault((a,u),result)
    return g,known


def compositions(m,k):
    if k==1:
        yield (m,)
    else:
        for i in range(1,m-k+2):
            for e in compositions(m-i,k-1):
                yield (i,)+e


def test(a,rng):
    n=len(a)
    deck=[]
    for i in range(n):
        p=[j for j in range(n) if i!=j]
        rng.shuffle(p)
        deck.append(restrict(a,p))
    rng.shuffle(deck)
    gs,known=moments(deck)
    g=walks(a)
    assert sorted(g)==sorted(gs)
    checks=0
    for k in range(1,n):
        direct=defaultdict(Q)
        exps=[e for m in range(k,n) for e in compositions(m,k)]
        for p in permutations(range(n),k):
            h=restrict(a,p)
            for e in exps:
                direct[h,e]+=prod(g[j]**r for j,r in zip(p,e))
        assert known[k]==direct
        checks+=len(direct)
    return checks


def main():
    rng=Random(314159)
    counts=Counter()
    for n,runs in [(3,4),(4,6),(5,8),(6,8),(7,3)]:
        for i in range(runs):
            a=[[0]*n for _ in range(n)]
            for j in range(n):
                for k in range(j):
                    a[j][k]=a[k][j]=int(rng.randrange(runs-1)<i)
            counts[n]+=test(restrict(a,range(n)),rng)
        print(n,"vertices",runs,"graphs",counts[n],"moments",flush=True)
    print("All",sum(counts.values()),"moments correct")


if __name__=="__main__":
    main()
