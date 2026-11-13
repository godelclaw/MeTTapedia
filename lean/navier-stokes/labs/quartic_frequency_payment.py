"""Finite checks for the selected quartic pressure payment in README.md.

These exact identities and Fourier partitions do not certify the analytic
kernel bounds, actual PDE histories, or the unpaid complementary source.
"""
from fractions import Fraction as F
from functools import lru_cache
from math import comb, factorial
import json

import sympy as s

from quasilinear_quartic_defect import terms, wave


def require(test, label):
    if not test:
        raise ArithmeticError(label)


def zero(expr, label):
    require(s.factor(expr) == 0, label)


def local_identities():
    r, q, z = s.symbols('r q z', real=True)
    cosine = z-1
    dv2 = r*r+q*q-2*r*q*cosine
    dpsi2 = r**4+q**4-2*r*r*q*q*cosine
    positive = ((r-q)**2*(3*r*r+2*r*q+3*q*q+4*r*q*z)
                + 4*r*r*q*q*z*(2-z))
    zero(4*dpsi2-dv2**2-positive, 'nonlinear inverse Holder identity')
    # One spatial derivative: resolve it parallel/perpendicular to v.
    a, b = s.symbols('a b', real=True)
    x2 = r*r*(a*a+b*b)
    y2 = 4*r*r*a*a
    diffusion = 4*x2+2*y2
    psi = r*r*(4*a*a+b*b)
    stress = r*r*(4*a*a+2*b*b)
    zero(psi-x2-3*y2/4, 'Psi chain rule')
    zero(stress-2*x2-y2/2, 'quadratic stress chain rule')
    zero(3*diffusion/8-psi-x2/2, 'Psi diffusion upper bound')
    zero(diffusion/2-stress-y2/2, 'stress diffusion upper bound')
    # Whole-space NS scaling of E,D,G and both original charges.
    require(-F(5,2)+F(11,2) == 3, 'coarse scaling')
    require(-3+6 == 3, 'low quadratic scaling')
    require(F(1,3)+F(2,3) == 1, 'velocity selector scaling')
    require(F(7,8)+F(1,8) == 1, 'quadratic selector scaling')
    require(4*F(1,8)-1 == -F(1,2), 'summable dyadic exponent')


@lru_cache(maxsize=None)
def cutoff(freq2, n):
    """A rational C8 low pass: one for |k|<=2^n, zero for |k|>=2^(n+1)."""
    t = F(freq2) / F(2)**(2*n)
    if t <= 1:
        return F(1)
    if t >= 4:
        return F(0)
    x = (t-1)/3
    integral = sum(F((-1)**j*comb(8,j), 9+j)*x**(9+j)
                   for j in range(9))
    return 1-F(factorial(17), factorial(8)**2)*integral


def blocks(freq2):
    top = freq2.bit_length()+2
    result = {n:cutoff(freq2,n)-cutoff(freq2,n-1)
              for n in range(-2,top)}
    result = {n:a for n,a in result.items() if a}
    require(sum(result.values()) == 1, 'exact partition of unity')
    require(all(a>0 for a in result.values()), 'nonnegative block weights')
    return result


@lru_cache(maxsize=None)
def low_indices(n, nu, n0):
    pp = F(2)**n
    mv = mq = n-8
    while F(2)**(3*mv) > F(nu**2,256**3*8)*pp**2:
        mv -= 1
    while F(2)**(8*mq) > F(2)**(7*n0)*pp:
        mq -= 1
    return mv,mq


def grouped_weights(k2, l2, h2, weights, nu, n0):
    """Independent high-pair ownership and low-pass telescoping check."""
    wk,wl,wh = weights
    result = {name:F(0) for name in ('coarse','velocity','pressure','trace')}
    result['coarse'] = cutoff(k2,n0)*cutoff(l2,n0)*cutoff(h2,n0)
    top = max(max(w) for w in weights)
    for n in range(n0+1,top+1):
        mv,mq = low_indices(n,nu,n0)
        for d in range(4):
            pairs = [(n,n-d)] if d == 0 else [(n,n-d),(n-d,n)]
            for a,b in pairs:
                result['velocity'] += wk.get(a,0)*wh.get(b,0)*cutoff(l2,mv)
                result['pressure'] += wl.get(a,0)*wh.get(b,0)*cutoff(k2,mq)
                result['trace'] += wk.get(a,0)*wl.get(b,0)*cutoff(h2,mq)
    return result


def fixture(m, nu=1024, n0=0):
    # Real, solenoidal, planar initial data for the actual 3D NS equation.
    amplitude, eps = 1, 2
    v = s.Matrix([amplitude*wave(0,1)-F(eps,m)*wave(1,1),
                  eps*(wave(1,0)+wave(1,1))])
    coefficients = [terms(c) for c in v]
    velocity = {k:tuple(c.get(k,s.Integer(0)) for c in coefficients)
                for k in set().union(*(c.keys() for c in coefficients))}
    physical = lambda k:(m*k[0],k[1])
    for k,a in velocity.items():
        zero(sum(x*y for x,y in zip(physical(k),a)), 'solenoidal mode')
    stress = [[terms(v[i]*v[j]) for j in range(2)] for i in range(2)]
    support = set().union(*(c.keys() for row in stress for c in row))
    energy = sum(stress[i][i].get((0,0),0) for i in range(2))
    require(energy <= 8, 'fixed energy envelope')
    pressure, speed = {}, {}
    for k in support:
        if k == (0,0):
            continue  # pressure mean is zero; the speed mean has zero derivative.
        kk = physical(k)
        norm2 = sum(x*x for x in kk)
        p = -sum(kk[i]*kk[j]*stress[i][j].get(k,0)
                 for i in range(2) for j in range(2))/norm2
        e = sum(stress[i][i].get(k,0) for i in range(2))
        if p:
            pressure[k] = s.cancel(p)
        if e:
            speed[k] = s.cancel(e)
    norms = {k:sum(a*a for a in physical(k))
             for k in set(velocity)|set(pressure)|set(speed)}
    weights = {k:blocks(n) for k,n in norms.items()}
    total = {name:F(0) for name in ('coarse','velocity','pressure','trace','residual')}
    counts = {name:0 for name in total}
    for k,p in pressure.items():
        for l,a in velocity.items():
            h = (-k[0]-l[0],-k[1]-l[1])
            if h not in speed:
                continue
            work = s.cancel(4*p*speed[h]*s.I*
                            sum(x*y for x,y in zip(physical(h),a)))
            if not work:
                continue
            work = F(work)
            assigned = {name:F(0) for name in total}
            for i,wi in weights[k].items():
                for j,wj in weights[l].items():
                    for ell,we in weights[h].items():
                        n = max(i,j,ell)
                        require(sorted((i,j,ell))[-2] >= n-3,
                                'resonant high pair')
                        names = []
                        if n <= n0:
                            names.append('coarse')
                        else:
                            pp = F(2)**n
                            low_v,low_p,low_e = (F(2)**d for d in (j,i,ell))
                            # c=1/256, Ecap=8; cube removes fractional powers.
                            if (low_v <= pp/256 and
                                low_v**3 <= F(nu**2,256**3*8)*pp**2):
                                names.append('velocity')
                            if low_p <= pp/256 and low_p**8 <= F(2)**(7*n0)*pp:
                                names.append('pressure')
                            if low_e <= pp/256 and low_e**8 <= F(2)**(7*n0)*pp:
                                names.append('trace')
                        require(len(names)<=1, 'disjoint selected roles')
                        name = names[0] if names else 'residual'
                        assigned[name] += wi*wj*we
                        counts[name] += 1
            grouped = grouped_weights(norms[k],norms[l],norms[h],
                                      (weights[k],weights[l],weights[h]),nu,n0)
            for name,value in grouped.items():
                require(value == assigned[name], 'exact grouped low-pass source')
            for name,value in assigned.items():
                total[name] += work*value
    alpha = F(m,m*m+4)
    beta = F(8*m**4+m*m-12,4*m**3*(m*m+4))
    delta = F(4*m*m+3,4*m**3*(4*m*m+1))
    expected = amplitude*eps**2*(-alpha*amplitude**2+(beta+delta)*eps**2)
    require(sum(total.values()) == expected, 'complete signed quartic source')
    return {'m':m,'nu':nu,'K':2**n0,'source':str(expected),
            'nonzero_sectors':[k for k,v in total.items() if v],
            'block_terms':counts}


def main():
    local_identities()
    reports = [fixture(1),fixture(1,n0=2),fixture(1024),
               fixture(4096),fixture(4096,1)]
    covered = set().union(*(set(r['nonzero_sectors']) for r in reports))
    require({'coarse','velocity','pressure','trace','residual'} <= covered,
            'informative separated and residual fixtures')
    print(json.dumps({'local_algebra':'PASS','exact_partition':'PASS',
                      'fixtures':reports,'continuum_payment':'analytic, not certified'},
                     sort_keys=True,indent=2))


if __name__ == '__main__':
    main()
