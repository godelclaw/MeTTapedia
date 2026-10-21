#!/usr/bin/env python3
"""Exact cold-parent source and scalar checks for an original-heat speed test.

Global small-data histories, the slow asymptotic coefficient and failure
of a speed proxy are analytic in README.md, not newly Lean-certified.
The complete signed OH-price is not refuted by this example.
"""
from fractions import Fraction as Q
import itertools
import json
import sympy as s

from caloric_tangent_projection import normalize
from actual_return_crossing import polynomial_interval
from critical_heat_resolvent import primitives
from current_spectrum_renewal import lap, moment, nonlinear, require, tangent, zero
from cyclic_pressure_history import seed, velocity_time_jets
from helicity_renewal import modes, sobolev_pair
from solenoidal_geometric_cost import add, eqv, f, harmonic, scale


def original_field():
    return normalize(add([harmonic((2,1,0)),f.scale(-2,harmonic((2,1,0))),{}],
                         [{},{},harmonic((1,2,0))],
                         [f.scale(Q(1,16),harmonic((0,2,1))),{},{}]))


def squared_radius(k):
    return sum(a*a for a in k)


def full_physical_source():
    U=original_field()
    N=nonlinear(U)
    W=[{k:c for k,c in row.items() if squared_radius(k)==2} for row in N]
    eqv(W,[{},{},f.scale(Q(3,2),harmonic((1,-1,0)))],
        'the exact generated slow source retains full pressure projection')
    require(s.Matrix([(2,1,0),(1,2,0),(0,2,1)]).det()==3,
            'the original rank-three lattice has index three')
    require(all(squared_radius(k)==5 and sum(k)%3==0 for k in modes(U)),
            'all original waves have the specified heat age and translation symmetry')
    unit=[k for k in itertools.product((-1,0,1),repeat=3) if squared_radius(k)==1]
    require(all(sum(k)%3 for k in unit),'the invariant lattice has no unit modes')
    zero(moment(U,0)-s.Rational(1537,512),'full original kinetic energy')
    zero(moment(U,2)-s.Rational(7685,512),'full original enstrophy')
    zero(moment(W,0)-s.Rational(9,8),'nonzero generated slow coefficient')
    zero(sobolev_pair(U,N,0),'full physical kinetic nonlinear work cancels')
    jets,pressure=velocity_time_jets(U,Q(2,3),2)
    eqv(jets[1],add(scale(Q(2,3),lap(U)),N),'full positive-viscosity momentum')
    eqv(jets[2],add(scale(Q(2,3),lap(jets[1])),tangent(U,jets[1])),
        'the full generated-parent derivative retains canonical pressure changes')
    require(all(sum(k)%3==0 for v in jets for k in modes(v)),
            'all retained physical time jets preserve the exact lattice')
    return {'initial_modes':len(modes(U)),'initial_radius_squared':5,
            'full_N_modes':len(modes(N)),
            'full_N_radii_squared':sorted({squared_radius(k) for k in modes(N)}),
            'slow_source_modes':len(modes(W)),'slow_source':'(3/2)e3 sin(x-y)',
            'original_E':'1537/512','original_Z':'7685/512','slow_source_E':'9/8',
            'pressure_modes':[len(p) for p in pressure],
            'velocity_time_jet_modes':[len(modes(v)) for v in jets],
            'scope':'finite full physical coefficients exact; preservation of the actual lattice uses translation symmetry and uniqueness, not future Fourier truncation'}


def heat_and_tail_coefficients():
    t,nu,delta=s.symbols('t nu delta',positive=True)
    picard=delta**2*(s.exp(-2*nu*t)-s.exp(-10*nu*t))/(8*nu)
    zero(s.diff(picard,t)+2*nu*picard-delta**2*s.exp(-10*nu*t),
         'the leading slow mode keeps both original parent heat ages')
    zero(picard.subs(t,0),'the slow packet was absent originally')
    zero(s.limit(s.exp(2*nu*t)*picard,t,s.oo)-delta**2/(8*nu),
         'the nonzero slow asymptotic coefficient has the exact denominator')
    a,b=s.symbols('a b',nonnegative=True)
    zero(s.limit((a*s.exp(-10*nu*t)+b*s.exp(-5*nu*t))/s.exp(-4*nu*t),t,s.oo),
         'original heat-speed and heat-strain decay faster than actual late speed squared')
    C=s.symbols('C',positive=True)
    ZU=s.Rational(7685,512)
    kappa=2**36*delta**2*ZU/nu**3
    chosen_delta2=nu**2/(24*C*2**36*ZU)
    zero((C*kappa*nu).subs(delta**2,chosen_delta2)-s.Rational(1,24),
         'the original discount coefficient is small without changing its rule')
    require(3*s.Rational(1,24)+s.Rational(1,4)+s.Rational(1,4)<1,
            'the actual original-kappa, heat and horizon prices all miss the speed proxy')
    return {'actual_history':'u0=delta U,delta/nu sufficiently small; complete global unforced3D solution from standard small-data contraction',
            'invariant_spectral_gap':'initial radius_squared5; allowed modes have radius_squared>=2; complement of the slow eigenspace has gap3',
            'leading_projection':'V_delta=delta^2 P2N(U)/(8nu)+O_Hs(delta^3/nu^2)!=0; e^(2nu t)u(t)->V_delta in Hs',
            'not_a_closed_model':'the second Picard term is only the leading coefficient; every later source, pressure and generated mode remains in the contraction remainder',
            'failed_proxy':'for every fixed C>0,some original delta,late finite time and prescribed finite H give ||u||inf^2/nu>C[kappa0 Z+1/H+||H_(nu t)u0||inf^2/nu+||grad H_(nu t)u0||inf]',
            'kappa_rule':'kappa0=2^36 Z0/nu^3; Z0=delta^2*7685/512; delta is chosen small, the coefficient rule is unchanged',
            'scope':'analytic reached periodic histories; no numerical tail time or smallness threshold certified; not a statement for every independently fixed horizon'}


def complete_signed_tail():
    q,nu,D=s.symbols('q nu D',positive=True)
    M0,L0=s.symbols('M0 L0',positive=True)
    P0,Q50=s.symbols('P0 Q50',real=True)
    M,L,P,Q5=q*q*M0,q*q*L0,q**3*P0,q**5*Q50
    F=(Q5+2*D*M*P)/nu**2-nu*L-4*D*M*L/nu
    zero(s.limit(F/(nu*L),q,0)+1,
         'the complete signed price retains dominant favorable physical viscosity')
    return {'complete_bill':'F_NF=(Q5+2DstarMP)/nu^2-nuL-4DstarML/nu',
            'actual_late_limit':'F_NF/(-nuL)->1; F_NF-kappa0ZJ_NF<0 on this SAME late actual history',
            'OH_status':'OH-price is NOT refuted; its complete signed invoice is favorable in this counterexample regime',
            'decision':'reject an unnecessary current-speed substitution; retain viscosity and the full joint signed price for nonperturbative histories',
            'scope':'functional homogeneity and actual high-Sobolev convergence are analytic; the scalar leading-order check is exact'}


def nonperturbative_crossing_payment():
    U=normalize(seed(Q(1)))
    N=nonlinear(U)
    x=s.symbols('x')
    samples=[(e*e,primitives(normalize(add(U,scale(e,N))))[2][0]) for e in (0,1,2)]
    poly=s.Poly(s.expand(s.interpolate(samples,x)),x)
    half=primitives(normalize(add(U,scale(Q(1,2),N))))[2][0]
    zero(poly.eval(s.Rational(1,4))-half,'an independent phase checks the complete quartic stock')
    c4range=polynomial_interval(poly,(s.Rational(19,5),s.Integer(4)))
    require(c4range[0]>s.Rational(1,200),'the full quartic stock stays positive at the crossing boundary')
    q,m,z,l,p,c3,c4,D=s.symbols('q m z l p c3 c4 D',positive=True)
    K=s.Integer(2)**36
    # Divide the complete physical invoice by nu^3; q=A/nu and Q5=0.
    J4=q*q*(m+q*c3+q*q*c4)
    invoice=2*D*q**5*m*p-q*q*l-4*D*q**4*m*l-K*q**4*z*z*(J4+D*q**4*m*m)
    coefficient=s.diff(invoice,D)
    zero(coefficient-q**5*m*(2*p-4*l/q-K*q**3*z*z*m),
         'the original energy discount retains the full derivative of the completion')
    require(K*32**3*7**2*5>4,
            'all q>=32,m>=5,z>=7,p<=2 have a strictly negative completion coefficient')
    zero(invoice.subs(D,0)+q*q*l+K*q**4*z*z*J4,
         'the remaining boundary price is strictly favorable with no extra allowance')
    return {'quartic_boundary_interval':[str(v) for v in c4range],
            'original_data':'u0=A W_e_star at the established Q5 boundary, every finite A>=32nu; m>=5,z>=7,p<=2,C3>0,C4>0',
            'full_price':'F_NF-kappa0 Z J_NF<0 for every Dstar>=0 at the boundary, with kappa0=2^36 Z0/nu^3 from the SAME original datum',
            'actual_paid_episode':'continuity of full fields and original coefficient gives nearby e<e_star histories whose complete forward sign crossing is paid: R_NF(t)+nu integral_0^t weight L<=R_NF0 on that common short prefix',
            'no_free_restart':'the original coefficient and prior expenditure remain fixed; this does not justify repeating the argument after the solution leaves that neighborhood',
            'scope':'complete local nonperturbative regeneration payment, analytic beyond the exact boundary/scalar certificates; no arbitrary-horizon or all-history payment'}


def main():
    print(json.dumps({'full_physical_source':full_physical_source(),
                      'actual_slow_history':heat_and_tail_coefficients(),
                      'full_signed_price':complete_signed_tail(),
                      'paid_regeneration':nonperturbative_crossing_payment(),
                      'status':'original-heat current-speed proxy fails on actual global small-data3D NS; complete signed OH-price remains unrefuted and unpaid for arbitrary data; global goal OPEN'},
                     indent=2,sort_keys=True))


if __name__=='__main__':
    main()
