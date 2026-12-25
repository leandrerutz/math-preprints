"""Finite checks for the preprints on Questions 13 and 14. Python 3.10+, standard library only.
Run with python checks.py. Do not run with -O. Finite tests do not prove the limits.
"""
from collections import Counter
from fractions import Fraction
from itertools import combinations, product
from math import factorial


def numbers():
    # Compute counts by cyclic separations and orientation, with no graph generation.
    k = 320000
    gaps = [1] * k
    gaps[::10000] = range(3, 66, 2)
    L = k + sum(gaps)
    S = sum(g+1 for g in gaps if g > 1)
    pairs = sum(2*(L-1-a) for a in range(20001, L//2-66)) - 2*S*L
    assert (L, S, pairs) == (641056, 1120, 281492534288)
    f = Fraction(99*pairs, 100*L**2)
    assert f > Fraction(2, 3)
    bound = 2*f / Fraction(5, 4) - 1
    assert bound > Fraction(1, 15)
    print("Q14 exact lower bound for (W(G-v)-W(G))/T(v):", bound, float(bound))

    # Q13. Count a unique largest part r by arbitrary sequences of smaller
    # parts on its left and right. Independently check gap >= 2 the same way.
    N = 160
    ways = [[1]+[0]*N for _ in range(N+1)]
    for m in range(N+1):
        for n in range(1, N+1):
            ways[m][n] = sum(ways[m][max(0, n-m):n])

    def count(n, gap):
        return sum(ways[r-gap][a]*ways[r-gap][n-r-a]
                   for r in range(gap, n+1) for a in range(n-r+1))
    for n in range(2,N+1):
        assert count(n,2)==count(n-1,1)
        assert ways[n][n] == 2**(n-1)
    # h! times Taylor coefficients in the polynomial certificate.
    P = (336,96,8,-1)
    def coeff(h):
        c = sum((240*(i==1)-P[i])*factorial(h)//factorial(h-i)
                for i in range(min(h+1,4)))
        return c + (2**h*P[h]*factorial(h) if h < 4 else 0)
    assert [coeff(h) for h in range(4)] == [0,0,0,6]
    for h in range(4,100):
        assert coeff(h)==h*((h-1)*(h-10)+144)-336 > 0
    print("Q13 largest-part identity via exact counts through n =",N,
          "and Taylor coefficients through degree 99: OK")


def subs(mask):
    v = mask
    while True:
        yield v
        if not v: break
        v = (v-1)&mask


class Graph:
    """Build a binary lift directly from per-layer presence masks.
    free[i] are the always-present bits allowed to change from layer i to i+1.
    """
    def __init__(self, present, free):
        self.L = len(present)
        self.ix, self.layer, self.adj = [], [], []
        for i,mask in enumerate(present):
            row = {}
            for w in subs(mask):
                row[w] = len(self.layer)
                self.layer.append(i)
                self.adj.append([])
            self.ix.append(row)
        self.n = len(self.adj)
        for i in range(self.L):
            j = (i+1)%self.L
            fixed = present[i]&present[j]&~free.get(i,0)
            choices = list(subs(present[j]&~fixed))
            for w,u in self.ix[i].items():
                for change in choices:
                    v = self.ix[j][(w&fixed)|change]
                    self.adj[u].append(v)
                    self.adj[v].append(u)

    def bfs(self, source, removed=-1, edge=(), parent=None):
        dist = [-1]*self.n
        dist[source] = 0
        queue = [source]
        if removed >= 0: dist[removed] = -2
        for u in queue:
            for v in self.adj[u]:
                if dist[v] != -1 or (edge and (u,v) in edge): continue
                dist[v] = dist[u]+1
                if parent is not None: parent[v] = u
                queue.append(v)
        assert len(queue)==self.n-(removed>=0)
        return dist

    def check_long(self, s, t, want, selected, lower):
        # Use an arbitrary BFS path, not a prescribed optimal route.
        parent = [-1]*self.n
        dist = self.bfs(s,parent=parent)
        assert dist[t]==want, (dist[t], want)
        hist = Counter()
        v = t
        seen = []
        while v != s:
            if self.layer[v] in selected:
                seen.append(self.layer[v])
                inc = self.bfs(s, removed=v)[t]-dist[t]
                hist[inc]+=1
                assert inc >= lower, (self.layer[v],inc,lower)
            v = parent[v]
        assert sorted(seen)==sorted(selected)
        return hist


def double_gap():
    # Reduced geometric instances of Lemma 2, not full Theorem 1 parameters.
    # Two separated special gaps of lengths 3 and 5. The long arc crosses
    # the other special gap, so the tested layers include absent symbols.
    k, hvals = 6, {0:1,3:3}
    L = 2*k+sum(h+1 for h in hvals.values())
    full = (1<<(k+2*sum(hvals.values())))-1
    pres, free = [full]*L, {}
    cursor, bit = 0,k
    for i in range(k):
        free[cursor] = 1<<i
        if i in hvals:
            h=hvals[i]
            for r in range(1,h+1):
                for z in range(cursor+1,cursor+2+r):
                    pres[z] &= ~(1<<bit)
                for z in range(cursor+2+r,cursor+h+4):
                    pres[z] &= ~(1<<(bit+1))
                bit+=2
            cursor+=h+3
        else: cursor+=2
    assert cursor==L
    G=Graph(pres,free)
    assert min(map(len,G.adj))==3
    hist=Counter()
    for a,b in [(0,5),(8,15)]:
        for target in ((1<<k)-1,full):
            hist.update(G.check_long(G.ix[a][0],G.ix[b][target],
                        L+b-a-2*(b-a-2), set(range(L))-set(range(a,b+1)),4))
    print("Q14 two-gap binary model, vertices",G.n,"increments",dict(hist))


def bounded_and_boundary():
    # Enumerate *all* single-vertex deletions and endpoint pairs in small
    # equal-layer lifts. Include wraparound intervals and adjacent updates.
    models = [(4,[(0,1,2)],(3,)), (4,[(0,1,2),(1,2,3)],()),
              (5,[(0,3,4)],(1,2)), (4,[(0,1,3)],(1,2))]
    for k,updates,private in models:
        L=2*k
        bit = len(private)
        free = {2*j:1<<i for i,j in enumerate(private)}
        missing = [0]*L
        for turns in updates:
            for a,b in zip(turns,turns[1:]+turns[:1]):
                z=(2*a+1)%L
                while True:
                    missing[z]|=1<<bit
                    if z==2*b: break
                    z=(z+1)%L
                bit+=1
        G=Graph([((1<<bit)-1)^x for x in missing],free)
        assert min(map(len,G.adj))>=3 and len(set(map(len,G.ix)))==1
        base = [G.bfs(x) for x in range(G.n)]
        gains=[0]*G.n
        maxone=maxsum=0
        for x in range(G.n):
            for layer in G.ix:
                sums = [0]*G.n
                for w in layer.values():
                    if w==x: continue
                    after=G.bfs(x,removed=w)
                    for y in range(x+1,G.n):
                        if y==w: continue
                        inc=after[y]-base[x][y]
                        assert 0<=inc<=8
                        maxone=max(maxone,inc)
                        gains[w]+=inc
                        sums[y]+=inc
                maxsum=max(maxsum,max(sums))
                assert max(sums)<=24
        B=[gains[v]-sum(base[v]) for v in range(G.n)]
        for j in range(1,L,2):
            P=G.ix[j][0]
            Q=G.ix[(j+1)%L][0]
            edge={(P,Q),(Q,P)}
            p,q=G.bfs(P,edge=edge),G.bfs(Q,edge=edge)
            assert p[Q]<=11 and B[P]-B[Q]==sum(q)-sum(p)
        print("Q14 equal layers, vertices",G.n,"max individual/layer",maxone,maxsum,
              "matching-edge identities",k)


def binary_words():
    # Scaled deterministic crossing cases. These use the exact graph G_k.
    # The geometric separation and gap inequalities are checked directly
    # instead of assuming the asymptotic typical-pair cutoffs at these k.
    for k,gaps in ((13,(1,4,1)),(15,(1,3,2,1))):
        ell=sum(gaps)
        g,g2=sorted(gaps,reverse=True)[:2]
        H=4+2*(g-g2>=2)
        m0=k+ell-2*g
        assert 2*(min(k+ell,2*k-ell-2,k+ell-2)-m0)-4>=H
        G=Graph([(1<<k)-1]*(2*k), {2*i:1<<i for i in range(k)})
        # Short arc from 0 to ell in increasing order. Every long-arc gap is 1.
        y=sum(1<<r for r in [sum(gaps[:i]) for i in range(1,len(gaps))]+list(range(ell+1,k)))
        interior={a for i in range(ell+1,k-1) for a in (2*i+1,2*i+2)}
        hist=Counter()
        for i,j in product(range(2),repeat=2):
            s,t=G.ix[i][0],G.ix[2*ell+j][y]
            hist.update(G.check_long(s,t,2*m0+1+(1-i)+j,interior,H))
        print("Q13 binary graphs k =",k,"vertices",G.n,"increments",dict(hist))
        del G


if __name__=='__main__':
    if not __debug__: raise RuntimeError("Assertions are required")
    numbers()
    bounded_and_boundary()
    double_gap()
    binary_words()
