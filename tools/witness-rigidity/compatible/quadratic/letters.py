"""Exact partitions induced by vector-valued one-site ternary quadratics."""

from itertools import product
from collections import Counter
F=range(3)
X=tuple(product(F,repeat=2))
G=tuple(i for i,(x,y) in enumerate(X) if x or not y)
S=tuple(i for i,(x,y) in enumerate(X) if x)
D=tuple(set(range(9))-set(G))
def canon(q):
    r={}
    return tuple(r.setdefault(a,len(r)) for a in q)
def parts():
    # A new scalar coordinate refines the partition by intersecting
    # equivalence relations. Equal partitions have identical refinements.

    allq={(0,)*9:()}
    for a,b,c,d,e in product(F,repeat=5):
        h=tuple((a*x+b*y+c*x*x+d*x*y+e*y*y)%3 for x,y in X)
        for t,base in list(allq.items()):
            v=canon(zip(t,h))
            if v not in allq: allq[v]=base+((a,b,c,d,e),)
    return allq
def diff(q,r,s):
    t,u=X[r];x,y=X[s]
    return q[3*((t+x)%3)+(u+y)%3]==q[3*((t-x)%3)+(u-y)%3]
def selected(q):
    return ''.join('V' if diff(q,i,1) else 'R' if diff(q,i,i) else 'M' for i in S)
def good(q):return not ({q[i] for i in G} & {q[i] for i in D})
def weight(q,a,b):
    w=Counter()
    for i in S:
        x,y=X[i]
        w[q[i]]+=1+(y==(a if x==1 else b))
    return sum(k*k for k in w.values())
def local():
    allq=parts()
    sep=[q for q in allq if good(q)]
    print('all',len(allq),'sep',len(sep),'palette',Counter(len(set(q[i] for i in G)) for q in sep))
    print('patterns',Counter(selected(q).count('M') for q in sep))
    print('singles',[(q,selected(q),allq[q]) for q in sep if 'M' not in selected(q)])
    print('max weighted',max(min(weight(q,j,-j%3) for j in F) for q in sep))
    print('max free',max(min(weight(q,i,j) for i in F for j in F) for q in sep))
    assert (len(allq),len(sep)) == (1242,250)
    small = [q for q in sep if len({q[i] for i in G}) == 2]
    single = [q for q in sep if 'M' not in selected(q)]
    assert (len(small),len(single)) == (3,5)
    assert all(q in single for q in small)
    assert all(min(weight(q,j,-j%3) for j in F) <= 32 for q in sep)
    assert all(max(weight(q,j,-j%3) for q in sep) > 32 for j in F)
if __name__=='__main__':local()
