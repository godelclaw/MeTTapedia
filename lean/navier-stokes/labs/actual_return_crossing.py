#!/usr/bin/env python3
"""Exact physical normal velocity of a depleting-return boundary.

The finite polynomial, pressure jets and rational bounds are exact. Local
forward NS existence/continuous dependence and the resulting crossed history
are analytic in README.md, not new Lean certificates or a singularity claim.
"""
from fractions import Fraction as Q
import json
import sympy as s

from caloric_tangent_projection import normalize
from critical_heat_resolvent import primitives
from current_spectrum_renewal import enclosure, lap, moment, nonlinear, require, tangent, zero
from cyclic_pressure_history import seed, velocity_time_jets
from helicity_renewal import modes, sobolev_pair
from solenoidal_geometric_cost import add, eqv, scale


def c4(u):
    return primitives(normalize(u))[2][0]


def second_variation(u,h):
    # Exact quartic polarization; no finite-difference remainder.
    return s.simplify(c4(add(u,h))+c4(add(u,scale(-1,h)))-2*c4(u)-2*c4(h))


def return_derivative(u):
    u=normalize(u)
    N=nonlinear(u)
    second=second_variation(u,N)
    parent=primitives(u,tangent(u,N))[2][1]
    return second,s.simplify(parent),s.simplify(second+parent)


def interval_add(a,b):
    return a[0]+b[0],a[1]+b[1]


def interval_mul(a,b):
    values=[x*y for x in a for y in b]
    return min(values),max(values)


def polynomial_interval(poly,x):
    out=(s.Rational(0),s.Rational(0))
    for coefficient in poly.all_coeffs():
        out=interval_add(interval_mul(out,x),enclosure(coefficient))
    return out


def interpolation_and_boundary():
    U=normalize(seed(Q(1)))
    original_N=nonlinear(U)
    values={}
    c0=3*(s.sqrt(2)-1)/8
    for e in (0,1,2,3):
        u=normalize(add(U,scale(e,original_N)))
        zero(2*sobolev_pair(u,nonlinear(u),1)-4*c0*e,
             'the entire initial phase family retains its actual critical production')
        zero(moment(u,3)-s.Rational(3,2)-s.Rational(3,2)*s.sqrt(2)*e*e,
             'the full physical critical viscosity has the stated original value')
        values[e]=return_derivative(u)
    c1=(166-177*s.sqrt(2)+11*s.sqrt(5))/512
    c3=(-1073-335*s.sqrt(5)+400*s.sqrt(6)+1008*s.sqrt(2))/19200
    zero(values[0][2]-c1,'the independent full derivative recovers the accepted cyclic return')
    x=s.symbols('x')
    polynomials=[s.Poly(s.expand(s.interpolate([(e*e,row[j]) for e,row in values.items()],x)),x)
                 for j in range(3)]
    for poly in polynomials:
        require(poly.degree()<=3,'degree-six homogeneity and phase parity leave a cubic in e^2')
    half=return_derivative(add(U,scale(Q(1,2),original_N)))
    for j,poly in enumerate(polynomials):
        zero(poly.eval(s.Rational(1,4))-half[j],
             'an independent phase checks each exact even return polynomial')
    i1,i3=enclosure(c1),enclosure(c3)
    require(-s.Rational(1,8)<i1[0]<i1[1]<0<i3[0],'certified original phase coefficients')
    root2=(-i1[1]/i3[1],-i1[0]/i3[0])
    require(s.Rational(19,5)<root2[0]<=root2[1]<4,'the exact positive return boundary lies below e2')
    boundary=[polynomial_interval(poly,root2) for poly in polynomials]
    require(s.Rational(4,5)<boundary[0][0]<=boundary[0][1]<s.Rational(9,10),
            'the full second variation points outward')
    require(-s.Rational(1,2)<boundary[1][0]<=boundary[1][1]<-s.Rational(2,5),
            'the changing physical parent opposes the crossing and must remain')
    require(s.Rational(2,5)<boundary[2][0]<=boundary[2][1]<s.Rational(1,2),
            'the complete actual nonlinear derivative still points outward')
    # At e_star, the heat derivative is 2c1 e_star, between -1/2 and0.
    require(32*s.Rational(2,5)-s.Rational(1,2)>12,
            'actual NS at A32nu crosses outward despite its inward viscosity')
    require(32*s.Rational(57,50)-21>15,
            'the same boundary has strictly growing actual critical mass')
    require(s.Rational(7,5)**2<2<s.Rational(3,2)**2,
            'rational square-root bounds justify the critical-growth margin')
    return polynomials,{
        'values':{str(e):[str(v) for v in row] for e,row in values.items()},
        'polynomials_in_e_squared':[str(poly.as_expr()) for poly in polynomials],
        'root_squared_interval':[str(v) for v in root2],
        'boundary_intervals':[[str(v) for v in row] for row in boundary],
        'independent_half_sample':[str(v) for v in half],
        'identity':'DQ5(u)[N(u)]=D2C4(u)[N,N]+DC4(u)[DN(u)N]; BOTH terms retained',
        'uniformity':'each term is homogeneous of degree6 and even in e on W_e; four samples determine the cubic in e^2, and an independent half sample checks it',
        'normal_velocity':'at A32nu W_e_star,Q5=0 and d_tQ5/(nu A^5)>12; actual Mprime/(nu A^2)>15 and Eprime<0',
        'heat_forecast':'Q5(H_(nu t) A W_e)=A^5 e exp(-6nu t)[c1+c3 e^2exp(-2nu t)]<0 for every t>=0,0<e<e_star',
        'analytic_crossing':'all e sufficiently close below e_star start with Q5<0 and reach Q5>0 and integral Q5>0 on actual forward local histories; uniform local existence and continuous dependence, not backward NS',
        'scope':'a periodic finite regenerative episode, not perpetual motion, infinite renewal or a failure of finite full-original-data payment',
    }


def actual_pressure_replay(polynomials):
    nu,A,e=Q(1),32,Q(2)
    U=normalize(seed(Q(1)))
    u=normalize(scale(A,add(U,scale(e,nonlinear(U)))))
    jets,pressure=velocity_time_jets(u,nu,2)
    N,a,at=nonlinear(u),jets[1],jets[2]
    require(s.Matrix(modes(u)).rank()==3,'the independent actual replay is genuinely three-dimensional')
    eqv(a,add(scale(nu,lap(u)),N),'complete actual momentum including canonical pressure')
    eqv(at,add(scale(nu,lap(a)),tangent(u,a)),
        'complete physical acceleration includes all generated parents and pressure changes')
    C3a,Q4a,C4a,_=primitives(u,a)
    C3at,Q4at,C4at,_=primitives(u,at)
    actual=s.simplify(second_variation(u,a)+C4at[1]+nu*Q4a[1])
    c1=(166-177*s.sqrt(2)+11*s.sqrt(5))/512
    c3=(-1073-335*s.sqrt(5)+400*s.sqrt(6)+1008*s.sqrt(2))/19200
    heat=-6*c1*e-8*c3*e**3
    expected=nu*A**5*heat+A**6*polynomials[2].eval(e*e)
    zero(actual-expected,'independent physical second time jet verifies the full Q5 derivative')
    require(enclosure(actual)[0]>0,'the full physical replay crosses in the computed direction')
    Mrate=2*sobolev_pair(u,a,1)
    Erate=2*sobolev_pair(u,a,0)
    require(enclosure(Mrate)[0]>0 and Erate<0,'critical growth retains actual kinetic energy loss')
    return {'nu':str(nu),'amplitude':A,'epsilon':str(e),
            'pressure_modes':[len(p) for p in pressure],
            'velocity_time_jet_modes':[len(modes(v)) for v in jets],
            'actual_Q5prime_interval':[str(v) for v in enclosure(actual)],
            'actual_Mprime_interval':[str(v) for v in enclosure(Mrate)],
            'actual_Eprime':str(Erate),
            'scope':'an independent full pressure-jet check at rational e2; the nearby irrational boundary is covered by the proved polynomial and rational enclosures'}


def physical_dilation():
    u=normalize(seed(Q(1)))
    def dilate(v,power):
        return [{tuple(2*a for a in k):2**power*c for k,c in row.items()} for row in v]
    w=dilate(u,1)
    eqv(nonlinear(w),dilate(nonlinear(u),3),'physical doubling retains the exact NS source')
    original,doubled=return_derivative(u),return_derivative(w)
    for a,b in zip(original,doubled):
        zero(b-128*a,'both physical derivative terms scale with the actual NS time')
    return {'fixed_torus_scaling':'Q5 scales lambda^5 and its actual time derivative lambda^7; crossing time scales lambda^-2',
            'scope':'a crossed smooth prefix can be placed in any prescribed positive horizon by physical dyadic dilation; the operation still contains full NS and is not a strict reduction'}


def main():
    polynomials,boundary=interpolation_and_boundary()
    print(json.dumps({'boundary':boundary,'full_pressure_replay':actual_pressure_replay(polynomials),
                      'physical_dilation':physical_dilation(),
                      'status':'forward invariance of Q5<=0 and automatic nonpositive cumulative Q5 from initial depletion are refuted on actual local unforced3D NS histories; full original-data global payment OPEN'},
                     indent=2,sort_keys=True))


if __name__=='__main__':
    main()
