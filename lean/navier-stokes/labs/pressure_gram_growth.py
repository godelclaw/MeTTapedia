"""One actual NS datum defeats every fixed positive pressure-speed metric.

Exact complete Fourier tangents and matrix inequalities are checked here.
The common actual PDE interval and the metric-family conclusions are
analytic in README.md, not new Lean or arbitrary-data certificates.
"""
import json
from fractions import Fraction as Q

import sympy as s
import quartic_pressure_class as q

f=q.f


def datum():
    sx,sy,sz=[q.mode(k,Q(1),True) for k in [(1,0,0),(0,1,0),(0,0,1)]]
    cx,cy,cz=[q.mode(k,Q(1),False) for k in [(1,0,0),(0,1,0),(0,0,1)]]
    return [f.add(sy,f.scale(4,f.mul(sz,cy))),
            f.add(f.scale(-2,sz),f.scale(4,f.mul(sx,cz))),
            f.add(f.scale(-2,sx),f.scale(2,f.mul(sy,cx)))]


def matrix(row):
    return s.Matrix([[s.Rational(row[0]),s.Rational(row[1])],
                     [s.Rational(row[1]),s.Rational(row[2])]])


def main():
    u=datum();q.physical(u)
    p=q.pressure(u);e=f.dot(u,u)
    N=q.source(u,p);H=[f.lap(c) for c in u]
    row=q.variation(u,p,e,N);heat=q.variation(u,p,e,H)
    q.need(row==(Q(40),-Q(22,3),Q(578,27)), 'exact full Euler Gram rate')
    q.need(heat==(-Q(3081,2),Q(0),-Q(32)), 'full viscous Gram rate')
    q.need(tuple(map(s.Rational,row))==q.independent_variation(u),
           'independent symbolic Fourier replay retains the same pressure derivative')
    E=q.mean(e);Z=-sum(q.pair(a,b) for a,b in zip(u,H))
    obs=(q.pair(e,e),q.pair(p,e),q.pair(p,p))
    q.need(E==Q(27,2) and Z==Q(45,2), 'original energy and enstrophy')
    q.need(obs==(Q(1857,8),Q(0),Q(44,9)), 'full initial pressure-speed Gram')
    q.need(sum(q.pair(a,b) for a,b in zip(u,N))==0,
           'all nonlinear kinetic energy work cancels')
    for k in [(1,0,0),(0,1,0),(0,0,1)]:
        q.need(any(k in a for a in u), 'no constant invariant spatial direction')
    A=matrix(row);D=128*A+matrix(heat)
    want=s.Matrix([[s.Rational(7159,2),-s.Rational(2816,3)],
                   [-s.Rational(2816,3),s.Rational(73120,27)]])
    q.need(D==want and D.det()==s.Rational(237943472,27),
           'one fixed positive-viscosity production matrix')
    rank_one=s.Matrix([[1,-1],[-1,1]])
    q.need(A==s.Rational(22,3)*rank_one+s.diag(s.Rational(98,3),s.Rational(380,27)),
           'Euler matrix has a positive exact decomposition')
    q.need(D==s.Rational(2816,3)*rank_one+
           s.diag(s.Rational(15845,6),s.Rational(47776,27)),
           'viscous matrix has a positive exact decomposition')
    lower=D-s.Rational(47776,27)*s.eye(2)
    q.need(lower[0,0]>=0 and lower[1,1]>=0 and lower.det()>=0,
           'the quoted uniform matrix lower bound is valid')
    q.need(D[0,0]-D[1,1]==s.Rational(47053,54)>0,
           'the rate also lies inside the canonical pressure contraction cone')
    q.need(A[0,0]>A[1,1]>0 and A.det()>0,
           'every amplitude lambda>=128nu keeps both matrix and cone positivity')
    # Direct physical replay at nu=1, lambda=128; no homogeneous formula is assumed.
    v=q.vector_scale(Q(128),u);pv=q.pressure(v);ev=f.dot(v,v)
    tangent=q.vector_add(q.source(v,pv),[f.lap(c) for c in v])
    q.need(q.variation(v,pv,ev,tangent)==tuple(128**4*Q(a) for a in
             [D[0,0],D[0,1],D[1,1]]), 'literal complete NS production at positive viscosity')
    print(json.dumps({
        'Euler_Gram_rate':list(map(str,row)),
        'heat_Gram_rate':list(map(str,heat)),
        'initial_E_Z_F_M_V':list(map(str,(E,Z,*obs))),
        'amplitude_condition':'lambda>=128nu',
        'normalized_NS_Gram_rate':[[str(a) for a in D.row(i)] for i in range(2)],
        'exact_determinant':str(D.det()),
        'matrix_lower_bound':'(47776/27) Id',
        'same_datum_metrics':'every nonzero fixed PSD weight; datum-dependent choices included',
        'evolving_weights_and_original_allowance':'not refuted',
        'scope':'analytic local actual NS interval, no high-record Z or singularity',
        'independent_algebra':'PASS'},indent=2,sort_keys=True))


if __name__=='__main__':
    main()
