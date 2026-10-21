#!/usr/bin/env python3
"""Exact constants for a signed critical-scale payment and its limitations.

The PDE estimates and reached release histories are analytic in README.md.
The remaining fine-scale signed history has no original-data payment here.
"""
from fractions import Fraction as Q
import json
import sympy as s

from caloric_tangent_projection import normalize
from critical_heat_resolvent import primitives
from current_spectrum_renewal import moment, nonlinear, require, zero
from cyclic_pressure_history import seed
from oscillatory_parent_release import horizontal_seed
from reciprocal_pattern_cycles import mode
from solenoidal_geometric_cost import add, f, harmonic, scale


def quartic_polarization():
    t=s.symbols('t')
    coefficients=s.symbols('c0:5')
    polynomial=sum(c*t**j for j,c in enumerate(coefficients))
    diff=lambda a:polynomial.subs(t,a)-polynomial.subs(t,-a)
    zero(s.Rational(2,3)*diff(1)-diff(2)/12-coefficients[1],
         'the exact quartic first derivative retains every mixed coefficient')
    U=normalize(seed(Q(1)))
    h=nonlinear(U)
    u=normalize(add(U,scale(Q(1,2),h)))
    C3,Q4,C4,_=primitives(u,h)
    values={j:primitives(normalize(add(u,scale(j,h))))[2][0] for j in (-2,-1,1,2)}
    zero(s.Rational(2,3)*(values[1]-values[-1])-(values[2]-values[-2])/12-C4[1],
         'independent full quartic values reconstruct its exact directional derivative')
    polarization=s.Rational(4**4,s.factorial(4))
    zero(4*polarization-s.Rational(128,3),'the conservative real quartic derivative constant')
    return {'full_quartic_derivative':str(C4[1]),
            'multilinear_constant':str(polarization),'derivative_constant':'128b/3',
            'analytic_bound':'|DC4(u)[h]|<=(128b/3)M^(3/2)||Lambda^.5h||2 from |C4|<=bM^2 and real quartic polarization',
            'scope':'exact quartic polarization coefficients and physical functional evaluations; the norm inequality is analytic'}


def complete_signed_square():
    M,nu,a,b,D,CN,Z,rho,x,J,Z0=s.symbols('M nu a b D C_N Z rho x J Z0',positive=True)
    K=s.Integer(2)**36
    lower=M-a*M**s.Rational(3,2)/nu+a*a*M*M/nu**2
    zero(lower-M*(1+a*a*M/nu**2)/2-M*(a*s.sqrt(M)/nu-1)**2/2,
         'the same coercive completion retains a quadratic lower bound at every amplitude')
    A=s.Rational(128,3)*b+4*D
    C=A*A*CN*CN/(8*D*a*a)
    alpha=A*CN*M**s.Rational(3,2)*s.sqrt(Z*rho)/nu**2
    c=4*D*M/nu
    upper=A*A*CN*CN*M*M*Z*rho/(16*D*nu**3)
    zero(upper-(alpha*x-c*x*x)-c*(x-alpha/(2*c))**2,
         'the complete joint production is paid using only its existing completion diffusion')
    zero(upper-C*rho*Z/nu*(a*a*M*M/(2*nu**2)),
         'the physical scale rate has the exact reserve coefficient')
    kappa=K*Z0/nu**3
    threshold=K*Z0/(C*nu**2)
    zero((C*rho/nu-kappa)*Z*J-C*Z*J*(rho-threshold)/nu,
         'the scale threshold uses original Z0 with the unchanged discount rule')
    return {'joint_production':'Q5+2DstarMP <= (128b/3+4Dstar)C_N M^(3/2)sqrt(Z D2)',
            'reserve_lower_bound':'J_NF>=M(1+a^2M/nu^2)/2>=a^2M^2/(2nu^2)',
            'scale_constant':'Cscale=(128b/3+4Dstar)^2 C_N^2/(8Dstar a^2)',
            'complete_physical_bound':'F_NF-kappa0ZJ_NF+nuL <= [Cscale rho/nu-kappa0]ZJ_NF, rho=D2/L',
            'original_threshold':'rho0=2^36Z0/(Cscale nu^2)',
            'paid_episodes':'rho<=rho0 implies F_NF-kappa0ZJ_NF<=-nuL at every amplitude, with full pressure and all interacting parents',
            'remaining_price':'the actual SIGNED price on rho>rho0; no bound on its history follows from this square',
            'scope':'exact scalar identities; polarization, fractional product and actual evolution application are analytic; no frequency truncation or new control'}


def release_keeps_original_credit():
    V=normalize(horizontal_seed())
    zero(moment(V,0)-s.Rational(73,2),'original horizontal envelope energy')
    zero(moment(V,2)-191,'original full envelope gradient energy')
    rows=[]
    for n in (4,8,16):
        carrier=mode((0,0,n),n)
        u=normalize([f.mul(carrier,row) for row in V])
        expected=s.Rational(73,4)*n**4+s.Rational(191,2)*n**2
        zero(moment(u,2)-expected,'every carrier derivative and envelope derivative is retained')
        rows.append({'carrier':n,'original_Z_at_epsilon1':str(expected)})
    n,eps,nu,Zv,Jv,free,Gamma=s.symbols('n epsilon nu Z_v J_v free Gamma',positive=True)
    K=s.Integer(2)**36
    kappa=K*eps**2*(s.Rational(73,4)*n**4+s.Rational(191,2)*n**2)/nu**3
    leading=-K*s.Rational(73,4)*eps**2*Zv*Jv/nu**3
    zero(s.limit((free-kappa*Zv*Jv-Gamma*Jv)/n**4,n,s.oo)-leading,
         'the complete postrelease price keeps the original quartic carrier credit')
    return {'original_Z':'epsilon^2[73N^4/4+191N^2/2]',
            'carrier_checks':rows,
            'actual_history':'u_N(t_N+s)->v(s) in every required Sobolev norm on a common compact postrelease interval; v starts at epsilon^2 N(V)/(4nu)',
            'normalized_full_price_limit':'N^-4[F_NF-kappa0ZJ_NF-Gamma0J_NF] -> -2^36*73epsilon^2 Z(v)J_NF(v)/(4nu^3)<0',
            'decision':'this actual nonperturbative cold-parent test does not defeat OH-price; dropping original Z0 would change the tested claim',
            'scope':'the reached PDE history and strong limit reuse the analytic release argument; no payment for the entire history is asserted'}


def fine_modes_need_not_stretch():
    for n in (1,2,4):
        u=normalize([f.scale(Q(1,n),harmonic((0,0,n))),{},{}])
        require(not any(nonlinear(u)),'a transverse unforced shear has no nonlinear source')
        zero(moment(u,2)-s.Rational(1,2),'the original gradient budget is fixed while the frequency changes')
    n,nu,D,K,C,Ctry,q=s.symbols('n nu D K Cscale Ctry q',positive=True)
    M,Z,L=nu**2*q/(2*n),nu**2*q/2,nu**2*n*q/2
    J=M+D*M*M/nu**2
    kappa=K/(2*nu)
    bill=-nu*L-4*D*M*L/nu-kappa*Z*J
    numerator=s.together(-bill).as_numer_denom()[0]
    require(all(c>0 for c in s.Poly(numerator,n,nu,D,K,q).coeffs()),
            'the full signed price is strictly favorable throughout the exact heat history')
    # q=exp(-2nu n^2t); H=1/nu, Z0=nu^2/2, rho=n.
    envelope=nu*(C*n/2-K/4)
    Gamma0=Ctry*nu*(2+1/n**2)
    zero(s.limit((envelope-Gamma0)/(nu*n),n,s.oo)-C/2,
         'charging every fine mode would exceed the proposed original rate on a harmless actual history')
    return {'actual_flow':'u=(nu/n)exp(-nu n^2t)e1 sin(nz),H=1/nu',
            'original_Z':'nu^2/2','rho':'n','original_threshold':'2^36/(2Cscale)',
            'complete_signed_price':'-nuL-4DstarML/nu-kappa0ZJ_NF<0 for all time',
            'failed_stronger_price':'(Cscale/nu)Z(rho-rho0)_+<=Gamma0 is false for large n already at t0',
            'decision':'rho>rho0 is only necessary for a positive full bill; do not replace actual signed geometry by a cost for every fine mode',
            'scope':'an exact actual unforced shear; no repeated renewal or singularity is claimed'}


def main():
    print(json.dumps({'polarization':quartic_polarization(),
                      'full_signed_scale':complete_signed_square(),
                      'original_release':release_keeps_original_credit(),
                      'harmless_fine_history':fine_modes_need_not_stretch(),
                      'status':'coarse signed episodes paid at arbitrary amplitude; actual remaining fine-scale signed history OPEN, OH-price unproved, global unforced R3/T3 goal OPEN'},
                     indent=2,sort_keys=True))


if __name__=='__main__':
    main()
