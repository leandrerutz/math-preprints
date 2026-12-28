"""Independent exact checks of the introductory examples in the preprint."""
from itertools import product
from math import gcd


def powers(adj, h):
    n = len(adj)
    seq = [[1]*n]
    for _ in range(h):
        seq.append([sum(seq[-1][j] for j in v) for v in adj])
    return list(zip(*seq))


def rank(rows):
    basis = {}
    for w in rows:
        for i in range(len(w)):
            if w[i] == 0:
                continue
            if i not in basis:
                basis[i] = w
                break
            v = basis[i]
            w = [v[i]*a-w[i]*b for a,b in zip(w,v)]
            g = gcd(*w)
            if g:
                w = [x//g for x in w]
    return len(basis)


def pair(swap):
    # Labelling of Zhu and Yue, Prop. 4.3, for the pair of Lv et al.
    edges = [(1,4),(1,9),(1,10),(2,3),(3,9),(4,10),(5,9),(5,10),(7,10),(8,9)]
    adj = [set() for _ in range(10)]
    for i, j in product(range(1,5),range(5,9)):
        if (((i-1)//2 == (j-5)//2) != swap):
            edges.append((i,j))
    for i,j in edges:
        adj[i-1].add(j-1)
        adj[j-1].add(i-1)
    return adj


def test_pair():
    a,b = pair(False),pair(True)
    w = powers(a,9)
    assert w == powers(b,9)
    assert len(set(w)) == 10 and rank(w) == 8
    for g,ds in [(a,[3,5]),(b,[4,4])]:
        assert [i+1 for i,col in enumerate(g) if len(col)==2]==[6]
        assert sorted(len(g[j]) for j in g[5]) == ds
    k = next(k for k in range(10) if len({v[:k+1] for v in w}) == 10)
    print("10-vertex pair: rank 8, distinct at length",k)
    for i, row in enumerate(w):
        print(i+1, *row[1:k+1])


def family(k):
    # Bit i represents element i+1. Single masks index the subset part only.
    subsets = sorted(set(range(1,1<<k)) - {(1<<j)-1 for j in range(1,k)})
    n = 1<<k
    adj = [set() for i in range(n)]
    for j,s in enumerate(subsets,k):
        for i in range(k):
            if s & (1<<i):
                adj[j].add(i)
                adj[i].add(j)
    w = powers(adj,2*k)
    assert len(set(w)) == n
    assert rank(w) <= 2*k+1
    right = [1,2,0]+list(range(3,k))
    def act(s):
        return sum(1<<right[i] for i in range(k) if s & (1<<i))
    p = {i:j for i,j in enumerate(right)}
    p.update({i:k+subsets.index(act(s)) for i,s in enumerate(subsets,k) if s not in (4,5)})
    assert set(p.values()) == set(range(n)) - {k+subsets.index(s) for s in (2,6)}
    for i in p:
        assert {p[j] for j in adj[i] if j in p} == (adj[p[i]] & set(p.values()))
    print("k =",k,"n =",n,"distinct rows, rank",rank(w),"matching double deletions")


if __name__=="__main__":
    test_pair()
    for k in range(4,9):
        family(k)
