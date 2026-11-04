"""Exact constants and curl geometry for a coherent critical-flux test.

Flux integration, endpoint regularity and positive-time NS persistence are
analytic arguments. The published flux mechanism is reused, not claimed new.
"""
import json
import sympy as s
import mixed_parent_action as f


def endpoint_constants():
    C,M,gamma,ell=s.symbols('C M gamma ell',positive=True)
    planar_cap=4*s.pi*C/gamma
    critical_cap=2*M*s.sqrt(C)*planar_cap
    f.zero(critical_cap-8*s.pi*M*C**s.Rational(3,2)/gamma,
           'one signed hemisphere-flux bound pays the complete strong critical annulus norm')
    rho=s.symbols('rho',positive=True)
    inner=s.integrate(4*s.pi*rho**2*C**s.Rational(3,2)/ell**3,(rho,0,ell))
    f.zero(inner-s.Rational(4,3)*s.pi*C**s.Rational(3,2),
           'the assumed inner envelope contributes a radius-independent critical norm')
    p=s.Rational(3,2)
    f.zero(2*p-3,'the paid spatial vorticity norm is the strong critical exponent')
    return {'annulus_assumptions':'div omega=0, |omega|<=C/r², xi.n>=gamma>0, spherical angular ratio<=M',
            'strong_L3_over_2_power':'int_annulus |omega|^(3/2)<=8pi M C^(3/2)/gamma',
            'inner_ball_assumption':'|omega|<=C ell^-2 on B_ell',
            'inner_ball_contribution':'4pi C^(3/2)/3',
            'scope':'spatial conditional estimate; uniform-in-time original geometric constants are not derived'}


def actual_curl_geometry():
    rho=s.symbols('rho',positive=True);z=s.symbols('z',real=True)
    a,eps=s.symbols('a eps',positive=True);r=s.sqrt(rho*rho+z*z);q=z/r
    H=s.Function('H');Chi=s.Function('Chi');Beta=s.Function('Beta')
    h=H(q);chi=Chi(r);beta=Beta(r)
    t=s.symbols('t',real=True)
    hp=s.diff(H(t),t).subs(t,q)
    chip=s.diff(Chi(t),t).subs(t,r);betap=s.diff(Beta(t),t).subs(t,r)
    utheta=a*chi*h/rho+eps*beta*rho/2
    wrho=-s.diff(utheta,z);wz=s.diff(rho*utheta,rho)/rho
    predicted_rho=-a*chi*hp*rho/r**3-a*chip*h*z/(rho*r)-eps*betap*rho*z/(2*r)
    predicted_z=-a*chi*hp*z/r**3+a*chip*h/r+eps*beta+eps*betap*rho*rho/(2*r)
    f.zero(wrho-predicted_rho,'the full compact cutoff curl retains its radial and endcap terms')
    f.zero(wz-predicted_z,'the background curl and all endcap return flux are retained')
    f.zero(s.diff(rho*wrho,rho)/rho+s.diff(wz,z),'the complete vorticity is divergence free')
    annular=a*h/rho+eps*rho/2
    vort=s.Matrix([-s.diff(annular,z),s.diff(rho*annular,rho)/rho])
    expected=s.Matrix([-a*hp*rho/r**3,-a*hp*z/r**3+eps])
    for v in vort-expected:f.zero(v,'the same annulus has a positive axial background and radial conical curl')
    curl_source=s.diff(annular**2/rho,z)
    f.zero(curl_source-2*a*annular*hp/r**3,
           'the actual centrifugal nonlinearity generates a meridional parent, not a frozen scalar driver')
    return {'velocity':'u_theta=a Chi(r)H(z/r)/rho+(eps/2)Beta(r)rho',
            'middle_annulus_curl':'omega=-a Hprime(z/r)rhat/r²+eps ez',
            'full_cutoffs':'inner and outer curl return terms retained; cone asserted only in the middle annulus',
            'actual_NS_generated_source_theta':'curl[-(u.grad)u]_theta=2a u_theta Hprime/r³ on that annulus',
            'pressure':'the canonical Poisson pressure of the whole compact datum is retained; its curl is zero'}


def profile_and_energy():
    t=s.symbols('t',positive=True);c=s.Rational(3,4);d=s.Rational(7,8)
    midpoint=(c+d)/2
    q=s.symbols('q',positive=True)
    b=lambda x:s.exp(-1/x)
    eta=b(1-q)/(b(1-q)+b(q))
    midpoint_Hprime=s.diff(eta,q).subs(q,s.Rational(1,2))/(d-c)
    f.zero(midpoint-s.Rational(13,16),'the fixed angular observation lies inside the transition')
    f.zero(midpoint_Hprime+16,'the exact smooth angular transition has a nonzero derivative')
    angular_lower=4*s.pi/s.sqrt(d-c)
    f.zero(angular_lower-8*s.sqrt(2)*s.pi,
           'Holder gives a profile-independent lower critical mass per logarithmic radial scale')
    energy_angular=2*d/(1-d*d)
    f.zero(energy_angular-s.Rational(112,15),'the toroidal velocity has a uniform angular energy bound')
    a=eps=s.Rational(1,100)
    Ecore=2*s.pi*energy_angular*a*a
    Ebackground=s.Rational(64,15)*s.pi*eps*eps
    cap=2*(Ecore+Ebackground)
    rational_cap=cap.subs(s.pi,s.Rational(22,7))
    f.need(rational_cap<s.Rational(1,2),'the compact base leaves a uniform finite energy allowance for completion to unit energy')
    E=s.symbols('E',positive=True)
    f.zero(E+s.sqrt(1-E)**2-1,'a disjoint fixed unit-energy curl field completes the datum to exact energy one')
    cone_margin=(c-s.Rational(1,8))/(1+s.Rational(1,8))
    f.zero(cone_margin-s.Rational(5,9),'a small actual NS perturbation keeps a uniform positive hemisphere')
    f.need(cone_margin>s.Rational(1,2),'the positive-time cone retains a strict margin')
    bad_axis_dot=(13*s.sqrt(3)-s.sqrt(87))/32
    f.need(bad_axis_dot<s.Rational(1,2),
           'any uniformly admissible cone axis stays away from the intense polar bands in its equator')
    return {'smooth_profile':'H even,1 on |t|<=3/4,0 on |t|>=7/8, monotone between; standard flat exponential transition',
            'midpoint':'Hprime(13/16)=-16',
            'fixed_amplitudes':'a=eps=1/100',
            'base_energy_upper':str(cap),'rational_upper_using_pi_less_22_over_7':str(rational_cap),
            'exact_unit_energy':'base plus sqrt(1-E_base) times a disjoint fixed unit-energy solenoidal field',
            'axis_selection_gap':'cos(pi/6+arccos(13/16))=(13sqrt(3)-sqrt(87))/32<1/2',
            'positive_time_cone':'xi.ez>=1/2 on the same middle annulus for a datum-dependent short interval'}


def flux_and_gap():
    a,eps,r0,R,ell=s.symbols('a eps r0 R ell',positive=True)
    t=s.symbols('t',real=True);H=s.Function('H')
    flux_core=s.integrate(-2*s.pi*a*s.diff(H(t),t),(t,0,1)).subs({H(0):1,H(1):0})
    f.zero(flux_core-2*s.pi*a,'the intense conical part carries the same hemisphere flux through every middle radius')
    full_flux=lambda r:2*s.pi*a+s.pi*eps*r*r
    planar=s.integrate(2*s.pi*eps*t,(t,r0,R))
    f.zero(full_flux(R)-full_flux(r0)-planar,
           'the complete signed flux difference is exactly paid by the weak equatorial background')
    angular_ratio=16*a/(eps*r0*r0)
    f.zero(angular_ratio.subs({a:s.Rational(1,100),eps:s.Rational(1,100),r0:4*ell})-ell**-2,
           'uniform energy and a positive cone do not bound the angular Harnack ratio')
    critical_mass_lower=8*s.sqrt(2)*s.pi*a**s.Rational(3,2)*s.log(1/(4*ell))
    f.zero(s.diff(critical_mass_lower,ell)+8*s.sqrt(2)*s.pi*a**s.Rational(3,2)/ell,
           'the strong critical mass grows logarithmically as the inner radius shrinks')
    return {'hemisphere_flux':'Gamma(r)=2pi a+pi eps r² on 2ell<r<1/2',
            'annular_critical_mass_lower':'8sqrt(2)pi a^(3/2)log(1/(4ell))',
            'angular_ratio_at_r_4ell':'at least ell^-2 for a=eps',
            'source_of_gap':'weak equatorial magnitude channels; original higher norms and the angular-comparison constant grow',
            'scope':'actual smooth unit-energy data and analytic short positive-time NS persistence; no full-datum renewal or blowup claim'}


if __name__=='__main__':
    print(json.dumps({'endpoint':endpoint_constants(),'curl_geometry':actual_curl_geometry(),
                      'profile_and_energy':profile_and_energy(),'flux_and_gap':flux_and_gap(),
                      'status':'arbitrary-data R3/T3 history payment OPEN; geometric uniformity not supplied'},
                     indent=2,sort_keys=True))
