#!/usr/bin/env python3
"""Exact harmonic-boundary reduction and radius-account checks.

The local Stokes estimate is reused analytically from Wolf's pressure
projection. Harmonic interior estimates and actual local NS histories
remain analytic, not Lean-certified by these finite calculations.
"""

import hashlib
import json
from pathlib import Path

import sympy as s


def need(ok,label):
    if not ok:
        raise ArithmeticError(label)


def zero(expr,label):
    if isinstance(expr,s.MatrixBase):
        need(all(s.simplify(a)==0 for a in expr),label)
    else:
        need(s.simplify(expr)==0,label)


x=s.Matrix(s.symbols('x y z',real=True))
radial=x.dot(x)
grad=lambda f:s.Matrix([s.diff(f,y) for y in x])
jac=lambda v:s.Matrix(3,3,lambda i,j:s.diff(v[i],x[j]))
lap=lambda f:sum(s.diff(f,y,2) for y in x)
curl=lambda v:s.Matrix([s.diff(v[2],x[1])-s.diff(v[1],x[2]),
                       s.diff(v[0],x[2])-s.diff(v[2],x[0]),
                       s.diff(v[1],x[0])-s.diff(v[0],x[1])])


def harmonic_moments():
    R=s.symbols('R',positive=True)
    def integrate(poly):
        answer=0
        for powers,coefficient in s.Poly(s.expand(poly),*x).terms():
            if any(p%2 for p in powers):
                continue
            degree=sum(powers)
            answer+=coefficient*(2*R**(degree+3)/(degree+3)
                *s.prod(s.gamma(s.Rational(p+1,2)) for p in powers)
                /s.gamma(s.Rational(degree+3,2)))
        return s.simplify(answer)
    volume=integrate(1)
    zero(volume-4*s.pi*R**3/3,'three-dimensional ball volume')
    coefficient=5/(volume*R**2)
    for f in (x[0],x[1],x[2],x[0]**3-3*x[0]*x[1]**2,
              x[0]**5-10*x[0]**3*x[1]**2+5*x[0]*x[1]**4):
        zero(lap(f),'tested moment belongs to a harmonic polynomial')
        for j in range(3):
            zero(coefficient*integrate(x[j]*f)-s.diff(f,x[j]).subs(dict.fromkeys(x,0)),
                 'harmonic derivative reproducing moment')
    norm_squared=s.simplify(coefficient**2*integrate(x[0]**2))
    zero(norm_squared-15/(4*s.pi*R**5),'center derivative functional L2 norm squared')
    zero(norm_squared.subs(R,R/2)-120/(s.pi*R**5),'interior half-ball gradient constant')
    return {'center_constant_squared':'15/(4*pi)',
            'interior_constant_squared':'120/pi',
            'estimate':'||grad h||op,Linf(B_(R/2)) <= sqrt(120/pi)*R^(-5/2)*||h||L2(B_R)',
            'provenance':'general harmonic reproducing identity and Cauchy-Schwarz are analytic; polynomial moments and constants checked here'}


def stokes_affine_fixture():
    R=s.symbols('R',positive=True)
    a,b,c,d,e=s.symbols('a b c d e',real=True)
    p,q,r=s.symbols('p q r',real=True)
    S=s.Matrix([[a,b,c],[b,d,e],[c,e,-a-d]])
    A=s.Matrix([[0,-r,q],[r,0,-p],[-q,p,0]])
    u=(S+A)*x
    potential=(x.dot(S*x))/2
    auxiliary=(R**2-radial)*A*x/10
    zero(lap(potential),'the projected potential is harmonic')
    zero(s.trace(jac(auxiliary)),'auxiliary Stokes velocity is solenoidal')
    zero(-auxiliary.applyfunc(lap)+grad(potential)-u,'full Dirichlet Stokes equation')
    theta,phi=s.symbols('theta phi',real=True)
    boundary=R*s.Matrix([s.sin(theta)*s.cos(phi),s.sin(theta)*s.sin(phi),s.cos(theta)])
    zero(auxiliary.subs(dict(zip(x,boundary)),simultaneous=True),
         'auxiliary velocity vanishes on the entire spherical boundary')
    h=S*x
    v=u-h
    zero(v-A*x,'corrected field retains rotation and removes potential strain')
    zero((jac(v)+jac(v).T)/2,'corrected affine field has zero strain')
    zero(curl(v)-curl(u),'vorticity is reconstructed exactly')
    vector_potential=-x.cross(u)/3
    zero(curl(vector_potential)-u,'compactification uses the true solenoidal vector potential')
    chi=s.Function('chi')(radial)
    compact=curl(chi*vector_potential)
    zero(s.trace(jac(compact)),'a smooth radial cutoff keeps the complete field solenoidal')

    stretch,spin=s.symbols('stretch spin',positive=True)
    S0=s.diag(-stretch/2,-stretch/2,stretch)
    A0=s.Matrix([[0,-spin,0],[spin,0,0],[0,0,0]])
    U=(S0+A0)*x
    omega=curl(U)
    convection=jac(U)*U
    zero(-curl(convection)-stretch*omega,'actual full nonlinear curl has positive axial stretching')
    zero(omega-s.Matrix([0,0,2*spin]),'vorticity is nonzero and spatially constant in the core')
    zero(omega.applyfunc(lap),'positive viscosity has zero initial core curl contribution')
    zero(S0*omega-stretch*omega,'all initial stretching is in the removed harmonic component')
    pressure=s.Function('pressure')(*x)
    zero(curl(grad(pressure)),'the actual canonical pressure disappears only after taking curl')
    return {'Stokes_solve':'-Delta z+grad q=u, div z=0, z_boundary=0; h=grad q',
            'exact_affine_solution':'z=(R^2-|x|^2)*A*x/10, q=x.S.x/2, h=S*x, v=A*x',
            'actual_NS_core':'omega=2*spin*e_z, omega_t=stretch*omega at every nu>0 initially',
            'scope':'compact global datum from curl(chi*(-x cross u)/3), chi=1 on the core; actual local unforced NS passage is analytic',
            'warning':'the corrected v is not an independently evolving NS solution'}


def complete_coupling():
    V=s.Matrix(3,3,s.symbols('v0:9'))
    h00,h01,h02,h11,h12=s.symbols('h00 h01 h02 h11 h12')
    H=s.Matrix([[h00,h01,h02],[h01,h11,h12],[h02,h12,-h00-h11]])
    om=s.Matrix(s.symbols('om0:3'))
    D=s.Matrix(3,3,s.symbols('d0:9'))
    h=s.Matrix(s.symbols('h0:3'))
    v=s.Matrix(s.symbols('a0:3'))
    nu=s.symbols('nu',positive=True)
    domega=s.Matrix(s.symbols('l0:3'))
    physical=(V+H)*om-D*(v+h)+nu*domega
    corrected=V*om-D*v+nu*domega+(H*om-D*h)
    zero(physical-corrected,'full vorticity equation carries both harmonic coupling terms')
    return {'physical_equation':'omega_t+u.grad omega=omega.grad u+nu Delta omega',
            'corrected_equation':'omega_t+v.grad omega=omega.grad v+nu Delta omega+omega.grad h-h.grad omega',
            'same_paths':'along actual u-driven additive-noise trajectories, dlog|J e|/dt=e_t.S_v.e_t+e_t.grad(h).e_t',
            'boundary':'a pathwise interior claim is stopped on leaving the half-ball; an exit contribution is not deleted'}


def original_account():
    E,E0,R,R0,c,nu,Z,H=s.symbols('E E0 R R0 c nu Z H',positive=True)
    t=s.symbols('t',real=True)
    Rdot=s.symbols('Rdot',real=True)
    tau=H-t
    rate=c*s.sqrt(E)*R**s.Rational(-5,2)
    stock=tau*rate
    derivative=s.diff(stock,t)-2*nu*Z*s.diff(stock,E)+Rdot*s.diff(stock,R)
    wanted=-c*nu*tau*R**s.Rational(-5,2)*Z/s.sqrt(E)-s.Rational(5,2)*Rdot*stock/R
    zero(derivative+rate-wanted,'complete radius derivative retains the shrinking-boundary bill')
    adaptive=R0*(E/E0)**s.Rational(1,5)
    fixed_rate=c*s.sqrt(E0)*R0**s.Rational(-5,2)
    zero(rate.subs(R,adaptive)-fixed_rate,'remaining-energy radius keeps the observed bound constant')
    zero(derivative.subs({R:adaptive,Rdot:s.diff(adaptive,E)*(-2*nu*Z)})+fixed_rate,
         'energy-adaptive account pays without a reset or derivative price')
    initial=(H-t)*fixed_rate
    zero(s.diff(initial,t)+fixed_rate,'one original finite-horizon account')
    return {'physical_estimate':'c=sqrt(120/pi)*C_St, rate=c*sqrt(E(t))*R(t)^(-5/2)',
            'radius_bill':'Jprime+rate=-c*nu*(H-t)*R^(-5/2)*Z/sqrt(E)-(5/2)*(Rprime/R)*J',
            'surviving_choice':'R(t)=R0*(E(t)/E0)^(1/5), rate=c*sqrt(E0)*R0^(-5/2)',
            'original_stock':'J=(H-t)*c*sqrt(E0)*R0^(-5/2)>=0; Jprime+|alpha_h|<=0',
            'multiplicative_allowance':'exp(c*H*sqrt(E0)*R0^(-5/2)) for this harmonic deformation factor only',
            'scope':'every available smooth unforced prefix; zero-energy state treated separately; no global regularity assumed'}


def scale_and_coverage():
    Omega,E0,nu,c=s.symbols('Omega E0 nu c',positive=True)
    critical=s.sqrt(nu/Omega)
    energy=(E0/Omega**2)**s.Rational(1,5)
    zero(s.sqrt(E0)*critical**s.Rational(-5,2)-s.sqrt(E0)*nu**s.Rational(-5,4)*Omega**s.Rational(5,4),
         'critical-radius energy bound retains an excess quarter power')
    zero(energy/critical-E0**s.Rational(1,5)*nu**s.Rational(-1,2)*Omega**s.Rational(1,10),
         'the spatial one-tenth gap is not removed by the projection')
    ell,EU,stretch=s.symbols('ell EU stretch',positive=True)
    amplitude=ell**s.Rational(-3,2)/s.sqrt(EU)
    zero(amplitude**2*ell**3*EU-1,'sharp compact family has unit initial energy')
    zero(amplitude*stretch/ell-stretch*ell**s.Rational(-5,2)/s.sqrt(EU),
         'actual initial harmonic strain attains the inverse-radius exponent')
    a,b,R=s.symbols('a b R',positive=True)
    core_energy=(4*s.pi*R**5/15)*(s.Rational(3,2)*a*a+2*b*b)
    zero(core_energy-(2*s.pi*a*a*R**5/5+8*s.pi*b*b*R**5/15),
         'affine core energy counts both strain and rotation')
    local_energy=s.symbols('local_energy',positive=True)
    zero((s.sqrt(local_energy)*critical**s.Rational(-5,2)/Omega)**2
         -local_energy/(nu**s.Rational(5,2)*Omega**s.Rational(-1,2)),
         'a critical local-energy bound suffices for a small harmonic fraction in this estimate')
    lam,R0,H=s.symbols('lam R0 H',positive=True)
    original=H*s.sqrt(E0)*R0**s.Rational(-5,2)
    zero((H/lam**2)*s.sqrt(E0/lam)*(R0/lam)**s.Rational(-5,2)-original,
         'the complete original log allowance is NS scale invariant')
    zero(s.sqrt(E0/lam)*(R0/lam)**s.Rational(-5,2)-lam**2*s.sqrt(E0)*R0**s.Rational(-5,2),
         'the observation rate scales like the actual strain')
    return {'unpaid_at_critical_radius':'rate <= c*sqrt(E0)*nu^(-5/4)*Omega^(5/4), not an original bound on its time integral',
            'spatial_gap':'R_energy/R_critical=E0^(1/5)*nu^(-1/2)*Omega^(1/10)',
            'sharpness':'compact affine strain-plus-rotation data, normalized to unit energy, attain |grad h|~ell^(-5/2); actual short-time NS, not just a kinematic test',
            'missing_input':'critical local energy or equivalent depletion/renewal estimate along one fixed-datum history',
            'rescaling_test':'lambda=2 keeps the same relative complement: h_lambda=2h(2x,4t), v_lambda=2v(2x,4t), original log account unchanged',
            'Tao_filter':'the component cap uses solenoidality and energy only; an averaged equation retains its separate curl defect in the actual vorticity law',
            'completion':'no critical power gain, complete continuation allowance or singular solution established'}


if __name__=='__main__':
    output={'harmonic':harmonic_moments(),'Stokes':stokes_affine_fixture(),
            'coupling':complete_coupling(),'account':original_account(),'scale':scale_and_coverage()}
    output['source_sha256']=hashlib.sha256(Path(__file__).read_bytes()).hexdigest()
    print(json.dumps(output,indent=2))
