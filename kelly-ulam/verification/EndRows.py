from itertools import combinations

def changes(row):
    x = s = count = 0
    for v in row:
        x += v
        if x:
            t = 1 if x > 0 else -1
            if s and s != t:
                count += 1
            s = t
    assert x == 0
    return count

def tau(j, interior=False):
    return (-1)**(j//2 + (interior and j in [1,3]))

def expected(n, interior=False):
    return tuple(tau(j, interior)*tau(1, interior) for j in range(1,n+1))

total = 0
for p in range(3,10):
    k = p+1
    n = 2*k
    external = []
    internal = []
    for comb in combinations(range(n),k):
        if comb[0]:
            break
        total += 1
        w = tuple(1 if i in comb else -1 for i in range(n))
        if changes(w)<p-1:
            continue
        flips = [j for j in range(2,n,2) if w[j-1] != w[j]]
        if not flips:
            external.append(w)
        if w[0]==w[1] and len(flips)==1 and flips[0] < w.index(-1)+1:
            internal.append(w)
    assert external == [expected(n)]
    assert internal == [expected(n, True)]
assert total == 125462

def row(m,i,h=None):
    if i>=m-1:
        return row(m,m+1-i,None if h is None else m+1-h)[::-1]
    j = 0
    a = []
    for k in range(1,m+1):
        if k==i or k==h:
            a.append(0)
            continue
        j += 1
        a.append(tau(j,i==2))
    return a

def diff(a,b):
    return changes(u-v for u,v in zip(a,b))

def orders(p):
    m = 2*p+3
    assert diff(row(m,1),row(m,2)) == 0
    m += 1
    perms = []
    for a in range(3,m):
        u = row(m,1,a)
        for b in range(3,m+1):
            v = row(m,2,b)
            if diff(u,v) < p-1:
                continue
            assert a<b and 3<=a<=6 and m-2<=b<=m
            perms.append((a,b))
    n = 0
    for a,b in perms:
        for i,k in perms:
            c,dd = m+1-i,m+1-k
            omissions = {1:a,2:b,m:c,m-1:dd}
            if any(j in omissions and omissions[j]!=i for i,j in omissions.items()):
                continue
            n += 1
            assert (b,dd) in [(m-1,2),(m-2,3)]
            u = row(m,2,b)
            v = row(m,m-1,dd)
            if v[4] != u[4]:
                v = [-x for x in v]
            assert u[4:m-4] == v[4:m-4]
            assert u != v and diff(u,v)<=1
    return (m-3)*(m-2),len(perms),n

r = [orders(p) for p in range(3,61)]
assert tuple(map(sum,zip(*r))) == (306298,696,1856)
print("Normalized strings, left pairs, survivors, symmetric comparisons",total,*map(sum,zip(*r)))
print("All sign-template and omission cross-checks passed.")
