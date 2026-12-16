"""Extremal extension ratios for colour-balanced pins. Python 3.10+.

Addresses OpenGoat P vs NP survey 9408383b341d. TheLarkInn's proposal
on df6dde0d9286 suggests the general balanced maximum.

Profiles with the same support are combined as a convex hull after normalization
by the sum. A vector represents a ray and stores one realizing expression.
The all-zero ray has no conditional probability and remains zero in any context.
"""
from fractions import Fraction
from itertools import product, permutations
from functools import cache
from math import gcd


def primitive(x):
    g = gcd(*x)
    return tuple(i // g for i in x) if g else None


def cross(x, y):
    return primitive(tuple(x[i-1]*y[i-2] + x[i-2]*y[i-1] for i in range(3)))


def series(x, y):
    return primitive(tuple(a*b for a,b in zip(x,y)))


def hull(points):
    # Positive denominators preserve the orientation of three normalized points.
    def turn(a, b, c):
        return sum(a[i]*(b[i-2]*c[i-1]-b[i-1]*c[i-2]) for i in range(3))

    def half(seq):
        chain = []
        for v in seq:
            while len(chain) >= 2 and turn(chain[-2], chain[-1], v) <= 0:
                chain.pop()
            chain.append(v)
        return chain

    order = sorted(points, key=lambda x: (Fraction(x[0],sum(x)),Fraction(x[1],sum(x))))
    return set(half(order) + half(reversed(order)))


ONE = (1,1,1)


@cache
def rays(p):
    if sum(p) == 0:
        return {ONE:"free"}
    raw = {}

    def add(x, expr):
        # T(x) = cross(x,1), ignoring positive scale. From the first full
        # vector onward keep two terms, since T^2 = (I+T)/2 on actual weights.
        while x:
            raw.setdefault(x, expr)
            expr = f"T({expr})"
            y = cross(x, ONE)
            if all(x):
                raw.setdefault(y,expr)
                return
            x = y

    if sum(p) == 1:
        add(p, "e"+str(p.index(1)))
    for a in product(*(range(i+1) for i in p)):
        b = tuple(i-j for i,j in zip(p,a))
        if not sum(a) or a>b:
            continue
        for x,s in rays(a).items():
            for y,t in rays(b).items():
                add(series(x,y), f"({s}*{t})")
                add(cross(x,y), f"Q({s},{t})")
    groups = {}
    for x in raw:
        groups.setdefault(tuple(map(bool,x)), []).append(x)
    return {v:raw[v] for group in groups.values() for v in sorted(hull(group))}


def extremal(p, i=0, j=1):
    r = rays(p)
    best = max(Fraction(x[i],x[j]) for x in r if x[j])
    return best, {x:r[x] for x in r if x[j] and x[i] == best*x[j]}


if __name__ == "__main__":
    for p in sorted(product(range(3),repeat=3),key=sum):
        best, winners = extremal(p)
        print(p, len(rays(p)), best, list(winners))
        if p in [(1,1,1),(2,2,2)]:
            print(winners)
            for i,j,_ in permutations(range(3)):
                assert extremal(p,i,j)[0]==best
            print("all vertices", sorted(rays(p)))


def inside(x, vertices):
    """Direct Carathéodory test with exact barycentric signs, independent of hull ordering."""
    from itertools import combinations
    if not x or x in vertices:
        return True
    vs = [v for v in vertices if tuple(map(bool,v)) == tuple(map(bool,x))]

    def det(a,b,c):
        return (a[0]*(b[1]*c[2]-b[2]*c[1]) - a[1]*(b[0]*c[2]-b[2]*c[0])
                + a[2]*(b[0]*c[1]-b[1]*c[0]))

    for a,b in combinations(vs,2):
        if not det(x,a,b) and all((x[i]*sum(a)-a[i]*sum(x))*
                                  (x[i]*sum(b)-b[i]*sum(x)) <= 0 for i in range(3)):
            return True
    for a,b,c in combinations(vs,3):
        d = det(a,b,c)
        if d and all(t*d >= 0 for t in (det(x,b,c),det(a,x,c),det(a,b,x))):
            return True
    return False


def verify():
    cases = 0
    for p in product(range(3),repeat=3):
        target = rays(p)
        if sum(p) == 1:
            assert inside(p,target)
        for a in product(*(range(i+1) for i in p)):
            b = tuple(i-j for i,j in zip(p,a))
            for x in rays(a):
                for y in rays(b):
                    for op in (series,cross):
                        assert inside(op(x,y),target), (p,x,y,op)
                        cases += 1
    print("Bilinear images checked including unary and zero cases",cases)
    assert cases == 36212
    examples = {
        1: [(1,0,0), (0,1,4), (1,1,5), (1,4,5)],
        2: [(1,0,0), (0,1,24), (1,1,28), (1,4,34), (1,16,34)],
    }
    for r in (1,2):
        expected = {p for x in examples[r] for p in permutations(x)}
        assert set(rays((r,)*3)) == expected
        for a in product(range(r+1),repeat=3):
            b = tuple(r-i for i in a)
            if a>b or not sum(a):
                continue
            best = extremal(a)[0]*extremal(b)[0]
            print(a,b,best)
            assert (best == extremal((r,)*3)[0]) == (a==(1,0,0) and r==2)
        def T(x):
            return cross(ONE,x)
        m = T((1,0,0))
        v = (1,2**r,1)
        w = (1,1,2**r)
        u = (2**(r-1),1,1)
        assert series(u,T(series(v,cross(w,(1,0,0))))) in extremal((r,)*3)[1]
        assert series(u,cross(w,series(v,m))) == ((5,1,2) if r==1 else (34,1,4))
    assert cross(T(cross((0,0,1),(1,2,1))),T((1,0,0))) == (5,1,1)


if __name__ == "__main__":
    verify()
