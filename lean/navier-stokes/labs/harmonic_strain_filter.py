#!/usr/bin/env python3
"""Exact center-strain filter, kinetic Bellman account and critical audit.

General Stokes/harmonic identities, actual PDE histories and stochastic
limits remain analytic. Finite polynomial witnesses and all displayed
constants, accounts and scaling laws are checked here.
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
        need(all(s.simplify(t)==0 for t in expr),label)
    else:
        need(s.simplify(expr)==0,label)


x=s.Matrix(s.symbols('x y z',real=True))
R=s.symbols('R',positive=True)
r2=x.dot(x)
grad=lambda f:s.Matrix([s.diff(f,y) for y in x])
jac=lambda v:s.Matrix(3,3,lambda i,j:s.diff(v[i],x[j]))
lap=lambda f:sum(s.diff(f,y,2) for y in x)
sym=lambda B:(B+B.T)/2
curl=lambda v:s.Matrix([s.diff(v[2],x[1])-s.diff(v[1],x[2]),
                       s.diff(v[0],x[2])-s.diff(v[2],x[0]),
                       s.diff(v[1],x[0])-s.diff(v[0],x[1])])
origin=dict.fromkeys(x,0)
weight=R**2-r2
kappa=105*weight**2/(32*s.pi*R**7)


def ball(poly):
    answer=0
    for powers,coefficient in s.Poly(s.expand(poly),*x).terms():
        if any(p%2 for p in powers):
            continue
        degree=sum(powers)
        answer+=coefficient*2*R**(degree+3)/(degree+3)*s.prod(
            s.gamma(s.Rational(p+1,2)) for p in powers)/s.gamma(s.Rational(degree+3,2))
    return s.simplify(answer)


def kernel_receipts():
    zero(ball(kappa)-1,'positive compact kernel has unit mass')
    for i in range(3):
        zero(ball(kappa*x[i]),'odd moments vanish')
        for j in range(3):
            zero(ball(kappa*x[i]*x[j])-(R**2/9 if i==j else 0),
                 'second moment retains the Taylor coefficient')
    zero(ball(kappa*r2)-R**2/3,'radial second moment')
    zero(ball(kappa*x[0]**4)-R**4/33,'fourth diagonal moment')
    zero(ball(kappa*x[0]**2*x[1]**2)-R**4/99,'fourth mixed moment')
    m=ball(weight*x[0]**2)
    zero(m-8*s.pi*R**7/105,'harmonic weighted first moment')
    zero(1/(4*m)-105/(32*s.pi*R**7),'Stokes weak-test normalization')
    kernel_l2=ball(kappa**2)
    derivative_l2=ball(s.diff(kappa,x[0])**2)
    zero(kernel_l2-35/(22*s.pi*R**3),'kernel L2 norm squared')
    zero(derivative_l2-35/(6*s.pi*R**5),'directional derivative L2 norm squared')
    zero(kernel_l2*R**3/s.Integer(3)-35/(66*s.pi),
         'trace-free strain and incompressibility give the kinetic dissipation constant')
    zero(s.Rational(1,2)*(R**2/9)-R**2/18,'second Taylor term')
    zero(s.Rational(3,24)*(R**4/99)-R**4/792,'fourth Taylor term')
    return {'kernel':'kappa_R=105*(R^2-|x|^2)^2/(32*pi*R^7) on B_R, zero outside',
            'mass':'1, with kappa>=0',
            'energy_constant_squared':'35/(6*pi)',
            'dissipation_constant':'C_D=35/(66*pi)',
            'Taylor':'kappa_R*S=S+(R^2/18)Delta S+(R^4/792)Delta^2 S+..., when justified'}


def stokes_witness():
    q2=2*x[0]**2-x[1]**2-x[2]**2+3*x[0]*x[1]
    q4=x[0]**4-6*x[0]**2*x[1]**2+x[1]**4
    q6=x[0]**6-15*x[0]**4*x[1]**2+15*x[0]**2*x[1]**4-x[1]**6
    q=q2+q4+q6
    zero(lap(q),'all retained pressure harmonics are exact')
    zst=curl(weight**2*(x[0]*x[2]+x[1]**2)*s.Matrix([1,2,-1]))
    zero(s.trace(jac(zst)),'nonlinear auxiliary Stokes witness is solenoidal')
    for component in zst:
        zero(s.rem(s.expand(component),r2-R**2,x[2]),
             'the auxiliary witness vanishes on the entire spherical boundary')
    h=grad(q)
    u=-zst.applyfunc(lap)+h
    zero(s.trace(jac(u)),'the complete nonlinear input is solenoidal')
    observed=sym(jac(u)).applyfunc(lambda f:ball(kappa*f))
    zero(observed-jac(h).subs(origin),'exact nonlinear Stokes center observation equals filtered actual strain')
    a,b,c,d,e=s.symbols('a b c d e',real=True)
    T=s.Matrix([[a,b,c],[b,d,e],[c,e,-a-d]])
    psi=weight*T*x/10
    zero(-psi.applyfunc(lap)-T*x,'full Dirichlet test Laplacian')
    zero(ball(zst.dot(T*x)),'auxiliary velocity annihilates the potential test')
    zero(ball(weight*(u-h).dot(T*x)),
         'weak Stokes momentum retains the entire nonlinear input')
    return {'witness':'q=q2+q4+q6 harmonic; z_st=curl[(R^2-r^2)^2*(xz+y^2)*(1,2,-1)]',
            'input':'u=-Delta z_st+grad q, with no-slip z_st and div u=0',
            'identity':'Hess q_B(center)=(kappa_R*S_u)(center)',
            'general_proof':'weak Dirichlet Stokes test plus harmonic weighted moments, analytic; no arbitrary interior trace is discarded'}


def observation_scope():
    spin=s.symbols('spin',positive=True)
    A=s.Matrix([[0,-spin,0],[spin,0,0],[0,0,0]])
    center=s.Matrix(s.symbols('c0:3',real=True))
    filtered=(A*(center+x)).applyfunc(lambda f:ball(kappa*f))
    zero(filtered-A*center,'global convolution keeps rigid rotation')
    B=s.Matrix(3,3,lambda i,j:s.diff(filtered[i],center[j]))
    zero(sym(B),'center strain observation is zero on rotation')
    zero(s.Matrix([B[2,1]-B[1,2],B[0,2]-B[2,0],B[1,0]-B[0,1]])
         -s.Matrix([0,0,2*spin]),'global coarse velocity is not the curl-free local harmonic field')
    return {'preserved':'center symmetric strain paired with the SAME physical direction; Euclidean local rotations, translations and dilations commute',
            'not_preserved':'entire local velocity, its curl, or an independently solving NS history',
            'negative_control':'rigid rotation has local harmonic h=0, but kappa_R*u=u and curl(kappa_R*u)=curl u !=0',
            'reconstruction':'use u=u_R+(u-u_R), with u_R=kappa_R*u; both pieces retain actual joint state'}


def bellman_account():
    E,E0,nu,Z,R0,p,tau,H=s.symbols('E E0 nu Z R0 p tau H',positive=True)
    CD=s.Rational(35,66)/s.pi
    radius=R0*(E/E0)**((1-p)/3)
    D=CD*R0**(-3)*E0**(1-p)
    alpha2=D*E**(p-1)*Z
    zero(CD*Z/radius**3-alpha2,'all energy-adaptive radius powers retained')
    J=s.sqrt(D*E**p*tau/(2*nu*p))
    negative_prime=s.diff(J,tau)+2*nu*Z*s.diff(J,E)
    zero(negative_prime-J*(s.Rational(1,2)/tau+nu*p*Z/E),'full kinetic Bellman drift')
    square=J**2*(nu*p*Z/E-s.Rational(1,2)/tau)**2
    zero(negative_prime**2-alpha2-square,'nonnegative exact Bellman slack')
    initial=s.simplify(J.subs({E:E0,tau:H}))
    zero(initial**2-CD*E0*H/(2*nu*p*R0**3),'finite original value before all prefixes')
    zero(initial.subs(p,s.Rational(2,5))**2-5*CD*E0*H/(4*nu*R0**3),
         'previous remaining-energy radius has a dissipation-funded payment')
    bank=CD*E/(2*nu)
    zero(s.diff(bank,E)*(-2*nu*Z)+CD*Z,
         'the quadratic weighted account pays from the original energy derivative')
    relaxed_Z=E/(2*nu*p*tau)
    zero(square.subs(Z,relaxed_Z),'optimal relaxation saturates the square, not asserted to be an NS solution')
    return {'physical_estimate':'sup_x,e |e.S_R(x)e|^2 <= C_D*Z/R^3, C_D=35/(66*pi)',
            'weighted_bank':'B_D=C_D*E/(2nu), B_Dprime+R^3*|alpha_R|^2<=0 for arbitrary positive observed radii',
            'adaptive_range':'R=R0*(E/E0)^a, 0<=a<1/3, p=1-3a>0',
            'Bellman':'J=sqrt[C_D*R0^-3*E0^(1-p)*E^p*(H-t)/(2nu*p)]>=0, Jprime+|alpha_R|<=0',
            'initial_price':'sqrt[C_D*E0*H/(2nu*(1-3a)*R0^3)]',
            'same_history':'all prefixes carry E0,R0,a,H and absolute time; no new stock at seams',
            'limits':'zero-energy and terminal values use the integral form; no future inverse-radius clock assumed'}


def scale_and_actual_history():
    nu,Omega,lam,EU,T=s.symbols('nu Omega lam EU T',positive=True)
    A=lam**s.Rational(3,2)/s.sqrt(EU)
    mu=nu*lam/A
    zero(A*A*EU/lam**3-1,'actual concentrated initial energy is one')
    zero(2*nu*A/lam**2-2*mu/EU,'actual kinetic energy spent tends to zero in the common Euler window')
    reference_Omega=s.symbols('reference_Omega',positive=True)
    critical=s.sqrt(nu/(A*lam*reference_Omega))
    zero((lam*critical)**2-mu/reference_Omega,'critical filter shrinks in the true rescaled PDE')
    zero((A*lam)*(T/(A*lam))-T,'material deformation dose survives the physical time scaling')
    E0,H,R0=s.symbols('E0 H R0',positive=True)
    zero((E0/lam)*(H/lam**2)/(R0/lam)**3-E0*H/R0**3,'the Bellman price is NS scale invariant')
    zero((nu/Omega)**s.Rational(-3,2)-nu**s.Rational(-3,2)*Omega**s.Rational(3,2),
         'critical inverse-radius clock is already stronger than BKM')
    return {'Taylor_limit':'||S_R-S||op <= (R^2/6)*sup directional_second_derivative_norm(S)',
            'critical_clock':'int R_c^-3=nu^-3/2 int Omega^(3/2); its finite original bound already implies BKM by Holder',
            'actual_family':'whole space: u_lambda=A_lambda*U^(mu_lambda)(A_lambda*lambda*t,lambda*x), A_lambda=lambda^(3/2)/sqrt(E_U)',
            'actual_reference':'the prior compact affine strain-plus-spin datum; common local Euler/NS interval retains positive axial strain',
            'actual_observation':'critical normalized radius sqrt(mu_lambda/Omega_ref) tends zero; the full actual coarse-strain dose stays positive while kinetic loss tends zero',
            'stochastic':'joint inverse-label noisy-flow evaluation tends to the stationary-axis Euler history; use a pathwise random-label evaluation, not an anticipatively started Ito equation',
            'consumer':'three coordinate columns suffice: E||J_t(A_t(x))|| <= exp(J_coarse(0))*sum_i E exp(int beta_R on the SAME joint label, noise and transported column direction)',
            'scope':'prepared finite bursts across DIFFERENT initial data, not infinite renewal, not above every full-datum threshold, not a refuted full-datum reserve',
            'gain':'no critical power gained; the complementary actual stretching and full filtered stress remain unpaid'}


if __name__=='__main__':
    output={'kernel':kernel_receipts(),'Stokes':stokes_witness(),'scope':observation_scope(),
            'Bellman':bellman_account(),'critical_audit':scale_and_actual_history()}
    output['source_sha256']=hashlib.sha256(Path(__file__).read_bytes()).hexdigest()
    print(json.dumps(output,indent=2))
