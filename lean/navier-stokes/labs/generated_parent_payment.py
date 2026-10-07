#!/usr/bin/env python3
"""Actual generated-parent stretching and paid original-parent inputs.

Complete positive-viscosity NS jets retain canonical pressure and every
Fourier output. Exact interpolation, with the analytically justified
polynomial space, identifies the whole initial-amplitude family. Literal
vorticity and gradient contractions are checked independently.

The general projected evolution, input inequalities, short-time PDE
interpretation and continuation consumer are analytic, not Lean-certified.
The complete generated-parent history payment remains open.
"""

from fractions import Fraction as Q
import hashlib
import itertools
import json
import math
from pathlib import Path
import sys

import sympy as sy

import coupled_caloric_return as cc
import convex_parent_return as c
import pressure_memory_diffusion as pm
from cyclic_pressure_history import velocity_time_jets

f, require = cc.f, cc.require


def select(vector, low):
    return [{k:a for k,a in row.items()
             if (sum(q*q for q in k)==1 if low else sum(q*q for q in k)>1)}
            for row in vector]


def literal_triple(a,b,d):
    return c.mean(f.dot(f.curl(a),f.matvec(f.jac(b),f.curl(d))))


def cubic_derivative(jets,n,triple):
    result=0
    for i in range(1,n-1):
        for j in range(1,n-i):
            k=n-i-j
            require(max(i,j,k)<len(jets),'Complete time derivatives for the generated cubic')
            result+=math.factorial(n)//(math.factorial(i)*math.factorial(j)*math.factorial(k))*triple(jets[i],jets[j],jets[k])
    return Q(str(result))


def projected_balance():
    original=cc.initial((2,3,5),sine=False)
    first=c.nonlinear(original)
    returned=c.linearized(original,first)
    rows=[]
    for a,b,nu in ((Q(1,4),Q(1,32),Q(1)),(Q(-1,5),Q(1,19),Q(2,7))):
        # These states check identities, not reachability at a claimed time.
        u=c.addv(original,c.scale(f.QQ_I(a),first),c.scale(f.QQ_I(b),returned))
        v,w=select(u,True),select(u,False)
        cc.equal(c.addv(v,w),u,'The complete mean-zero field is split without deleting outputs')
        f.equal(f.trace(f.jac(u)),{},'The full state is incompressible')
        N=c.nonlinear(u)
        F=select(N,True)
        rhs=c.addv(c.scale(f.QQ_I(nu),[f.lap(x) for x in u]),N)
        wd=select(rhs,False)
        D=c.pairing([f.lap(x) for x in w],[f.lap(x) for x in w])
        g=c.pairing([f.scale(-1,f.lap(x)) for x in w],c.nonlinear(w))
        source=c.pairing([f.scale(-1,f.lap(x)) for x in w],c.nonlinear(v))
        mixed=c.pairing([f.scale(-1,f.lap(x)) for x in w],c.linearized(v,w))
        rate=2*c.pairing(w,wd,gradient=True)
        require(Q(str(rate))==-2*nu*Q(str(D))+2*Q(str(g+source+mixed)),
                'Full projected gradient evolution retains all self, source and mixed terms')
        require(c.pairing(w,F,gradient=True)==0,
                'The full original-parent force is orthogonal in the gradient balance')
        require(Q(str(g))==Q(str(literal_triple(w,w,w))),
                'The physical vorticity and nonlinear gradient work agree')
        rows.append(dict(nu=str(nu),self_work=str(g),source_work=str(source),
                         mixed_work=str(mixed),full_gradient_rate=str(rate),
                         original_parent_force_squared=str(c.pairing(F,F)),
                         scope='Full identity fixture; no reachability assertion'))
    return rows


def source_history():
    original=cc.initial((2,3,5),sine=False)
    source=c.nonlinear(original)
    # Construct the actual first source independently in Fourier coordinates.
    sine_x=cc.initial((0,0,1),sine=True)[2]
    cosine_y=cc.initial((1,0,0),sine=False)[0]
    shape=[{},{},f.mul(sine_x,cosine_y)]
    cc.equal(source,c.scale(10,shape),'The entire low-parent source depends on the actual A*C')
    cc.equal(c.nonlinear(shape),[{},{},{}],'The aligned source has no self nonlinearity')
    require(Q(str(c.pairing(shape,shape)))==Q(1,4) and
            Q(str(c.pairing(shape,shape,gradient=True)))==Q(1,2),
            'Exact source norms retain both input directions')
    cc.equal([f.lap(a) for a in shape],c.scale(-2,shape),'Source band has Laplacian eigenvalue two')
    for a,b,d in ((1,0,0),(0,1,0),(0,0,1),(1,1,0),(0,1,1),(1,0,1)):
        cc.equal(c.nonlinear(cc.initial((a,b,d),sine=False)),c.scale(a*d,shape),
                 'Quadratic polarization determines the complete source for arbitrary amplitudes')
    return dict(actual_source='N(v(t))=a(t)c(t) sin(x)cos(y) e_z; a,c are physical evolving amplitudes',
                aligned_history='q=d(t)sin(x)cos(y)e_z; dprime+2nu*d=a(t)c(t), d(0)=0',
                original_upper_price='|d(t)|<=E0*t*exp(-2nu*t)',
                self_nonlinearity='N(q(t))=0 for every signed scalar d(t)',
                remaining='The full generated w includes further parents; it cannot be replaced by q')


def quadratic(M,left,right):
    return f.dot(left,f.matvec(M,right))


def full_stretching_rate():
    original=cc.initial(sine=False)
    jets,_=velocity_time_jets(original,f.QQ_I(1),3)
    rows=[]
    for age,nu in ((Q(1,8),Q(1)),(Q(-1,9),Q(2,7))):
        u=c.addv(*(c.scale(f.QQ_I(age**j/Q(math.factorial(j))),v) for j,v in enumerate(jets)))
        v,w=select(u,True),select(u,False)
        B,V,G=f.jac(w),f.jac(v),f.jac(u)
        xi,zeta=f.curl(w),f.curl(v)
        pressure=f.tensor_pressure(f.tensor(u,u))
        P=f.hess(pressure)
        N=c.nonlinear(u)
        F=select(N,True)
        dF=f.jac(F)
        curlF=f.curl(F)
        wd=select(c.addv(c.scale(f.QQ_I(nu),[f.lap(a) for a in u]),N),False)
        Bd,xid=f.jac(wd),f.curl(wd)
        RB=pm.matrix_scale(-1,pm.matrix_add(f.matmul(B,V),f.matmul(V,B),
              f.matmul(V,V),pm.matrix_adv(u,V),dF))
        Rxi=c.addv(f.matvec(V,xi),f.matvec(G,zeta),
                  c.scale(-1,[f.adv(u,a) for a in zeta]),c.scale(-1,curlF))
        material_gradient=pm.matrix_add(pm.matrix_scale(f.QQ_I(nu),
              [[f.lap(a) for a in row] for row in B]),
              pm.matrix_scale(-1,f.matmul(B,B)),pm.matrix_scale(-1,P),RB)
        f.same_matrices(pm.matrix_add(Bd,pm.matrix_adv(u,B)),material_gradient,
                        'Actual projected material gradient retains the full original-parent force')
        material_curl=c.addv(c.scale(f.QQ_I(nu),[f.lap(a) for a in xi]),f.matvec(B,xi),Rxi)
        for a,b in zip(c.addv(xid,[f.adv(u,a) for a in xi]),material_curl):
            f.equal(a,b,'Actual projected material vorticity retains the force curl')
        literal=c.mean(f.add(quadratic(B,xid,xi),quadratic(Bd,xi,xi),quadratic(B,xi,xid)))
        self_work=c.mean(quadratic(f.matmul(pm.transpose(B),B),xi,xi))
        pressure_work=-c.mean(quadratic(P,xi,xi))
        parent_work=c.mean(f.add(quadratic(B,Rxi,xi),quadratic(B,xi,Rxi),quadratic(RB,xi,xi)))
        force_work=-c.mean(f.add(quadratic(B,curlF,xi),quadratic(B,xi,curlF),quadratic(dF,xi,xi)))
        mixed=0
        for k in range(3):
            dx=[f.diff(a,k) for a in xi]
            dB=pm.matrix_diff(B,k)
            mixed+=c.mean(f.add(quadratic(B,dx,dx),quadratic(dB,dx,xi),quadratic(dB,xi,dx)))
        diffusion=-2*nu*Q(str(mixed))
        require(Q(str(literal))==Q(str(self_work+pressure_work+parent_work))+diffusion,
                'The complete generated stretching derivative retains all pressure, parent and mixed diffusion work')
        require(force_work!=0,'The original-parent-motion contribution is informative')
        rows.append(dict(nu=str(nu),complete_rate=str(literal),self_geometry=str(self_work),
                         full_pressure=str(pressure_work),complete_parent_work=str(parent_work),
                         original_parent_motion_work=str(force_work),mixed_diffusion=str(diffusion),
                         scope='Exact complete identity fixture; the polynomial state is not claimed to be reached'))
    return dict(gradient_source='RB=-BV-VB-V^2-u.grad V-grad F, F=P1N(u)',
                vorticity_source='Rxi=Vxi+Gzeta-u.grad zeta-curl F',
                complete_rate='g(w)prime=integral xi^T(B^TB-P)xi+Rxi^TBxi+xi^TBRxi+xi^TRBxi-2nu sum_k[(dkxi)^TBdkxi+(dkxi)^T(dkB)xi+xi^T(dkB)dkxi]',
                fixtures=rows)


def parent_motion_payment():
    E0,nu,t,E,Z=sy.symbols('E0 nu t E Z',positive=True)
    age=sy.exp(-2*nu*t)
    R=7*E0*age*E/(2*nu)
    rate=sy.diff(R,t)-2*nu*Z*sy.diff(R,E)
    require(sy.simplify(rate+7*E0*age*(E+Z))==0,
            'The actual kinetic balance pays the original-parent motion in the stretching-rate equation')
    require(sy.Rational(5,2)**2>6 and sy.Rational(2)**2>3,
            'Exact rational bounds give 2sqrt(6)+sqrt(3)<7')
    return dict(actual_force='F=P1N(u); each of its three physical cosine amplitudes has absolute value<=E0 exp(-2nu*t)',
                retained_work='TF=-integral [(curl F)^T Bxi+xi^TB(curl F)+xi^T(grad F)xi]',
                work_bound='|TF|<=(2sqrt(6)+sqrt(3))*E0*exp(-2nu*t)*Y<=7E0*exp(-2nu*t)*Y',
                kinetic_reserve='RF=7E0*exp(-2nu*t)*||u(t)||_2^2/(2nu)',
                complete_payment='RFprime+|TF|<=0 on every actual smooth same-datum prefix',
                original_price='RF(0)=7E0^2/(2nu)',
                remaining='Fine-parent self geometry, full pressure and other signed mixed terms are retained, not assumed paid')


def scalar_reserve():
    x,z=sy.symbols('x z',nonnegative=True)
    require(sy.expand(x*x/4+9*z*z/4-3*x*z/2-(x-3*z)**2/4)==0,
            'The complete source and Hessian-parent input have an exact viscous Young payment')
    E,nu,t,Y,D=sy.symbols('E nu t Y D',positive=True)
    G=sy.symbols('G',real=True)
    ell=sy.sqrt(2*E)*sy.exp(-nu*t)
    chi=sy.exp(4*sy.sqrt(2*E)*sy.exp(-nu*t)/nu)
    chi0=sy.exp(4*sy.sqrt(2*E)/nu)
    input_work=9*E**2*sy.exp(-4*nu*t)/(2*nu)
    R=9*E**2*chi0*sy.exp(-4*nu*t)/(8*nu**2)
    Yrate=2*G+4*ell*Y+input_work-3*nu*D/2
    actual=chi*Yrate+sy.diff(chi,t)*Y+sy.diff(R,t)
    target=2*chi*G-3*nu*chi*D/2-input_work*(chi0-chi)
    require(sy.simplify(actual-target)==0,
            'The original-data reserve pays every original-parent input and retains the exact self defect')
    return dict(parent_bound='ell(t)=sqrt(2E0)*exp(-nu*t); ||grad v||infinity,||grad^2 v||infinity<=ell',
                high_band_gap='Y=||grad w||_2^2<=D/2; D=||Delta w||_2^2',
                full_balance='Yprime/2+nu*D=g(w)+source+mixed',
                paid_inputs='source+mixed<=2ell*Y+(3E0/2)*exp(-2nu*t)*sqrt(D)',
                weight='chi(t)=exp(4sqrt(2E0)*exp(-nu*t)/nu), chi0=chi(0)',
                reserve='J=chi*Y+R, R=9E0^2*chi0*exp(-4nu*t)/(8nu^2)',
                original_price='J(0)=9E0^2*chi0/(8nu^2); w(0)=0',
                complete_defect='Jprime+(3nu/2)*chi*D<=2chi*g(w)-(9E0^2/(2nu))*exp(-4nu*t)*(chi0-chi)',
                continuation_consumer='If 2integral chi*g(w)<=nu*integral chi*D+K before all same-datum prefixes, then ||grad u||_2^2<=E0+J(0)+K',
                OPEN='The signed self-history allowance K for every finite amplitude, then arbitrary-data and both-domain transfer',
                physical_scope='Actual smooth mean-zero unforced periodic family, all finite amplitudes and positive viscosity; analytic inequalities')


def onset_family():
    # Homogeneity, independent sign translations and the three invariant
    # zero-parent limits give this complete parameter polynomial space.
    # Multiplication by nu^(7-n) puts each order n=3..7 in total degree ten.
    powers=[(a,b,c0,10-a-b-c0) for a,b,c0 in itertools.product((2,4,6),repeat=3)
            if a+b+c0<=10]
    points=[(1,1,1),(1,1,2),(1,1,3),(1,2,1),(1,2,2),
            (1,3,1),(2,1,1),(2,1,2),(2,2,1),(3,1,1)]
    matrix=sy.Matrix([[a**i*b**j*c0**k for i,j,k,l in powers] for a,b,c0 in points])
    require(len(powers)==10 and matrix.det()!=0,'Exact unisolvence for the ENTIRE degree-ten parameter space')
    values={n:[] for n in range(3,8)}
    rows=[]
    for point in points:
        jets,pressure=velocity_time_jets(cc.initial(point,sine=False),f.QQ_I(1),5)
        w=[select(v,False) for v in jets]
        require(w[0]==[{},{},{}],'The actual generated part starts empty')
        derivative_rows=[]
        for n in range(3,8):
            a=cubic_derivative(w,n,cc.triple)
            b=cubic_derivative(w,n,literal_triple)
            require(a==b,'Independent literal vorticity matches the complete nonlinear gradient derivative')
            values[n].append(sy.Rational(a.numerator,a.denominator))
            derivative_rows.append(str(a))
        rows.append(dict(amplitudes=point,nu='1',generated_stretching_derivatives3_to7=derivative_rows,
                         complete_velocity_modes=[len(set().union(*v)) for v in jets],
                         complete_pressure_modes=[len(p) for p in pressure]))
        print(json.dumps(dict(completed_point=point,onset=derivative_rows[-1])),file=sys.stderr,flush=True)
    coefficients={}
    for n in range(3,8):
        coeff=matrix.inv()*sy.Matrix(values[n])
        expected=sy.Matrix([sy.Rational(13223,576) if n==7 and power==(4,2,4,0) else 0 for power in powers])
        require(coeff==expected,'The complete family polynomial has the stated onset, with no omitted viscosity terms')
        coefficients[n]=[[*power,str(a)] for power,a in zip(powers,coeff) if a]
    # Independent positive-viscosity jet, outside the interpolation data.
    jets,_=velocity_time_jets(cc.initial(sine=False),f.QQ_I(Q(2,7)),5)
    w=[select(v,False) for v in jets]
    high=[cubic_derivative(w,n,literal_triple) for n in range(3,8)]
    require(high==[Q(0)]*4+[Q(13223,576)],'An independent viscosity reconstructs the complete family coefficient')
    heat=[c.addv(v,c.scale(-f.QQ_I((-Q(2,7))**n),jets[0])) for n,v in enumerate(jets)]
    require(cubic_derivative(heat,7,literal_triple)==Q(8393,576),'Original-heat comparison retains its earlier independent coefficient')
    return dict(complete_parameter_powers=powers,interpolation_determinant=str(matrix.det()),
                jet_order=5,fixtures=rows,family_derivative_coefficients=coefficients,
                actual_short_time='g(Q1u(t))=(13223/2903040)*A^4*B^2*C^4*t^7+O_{A,B,C,nu}(t^8)',
                heat_subtraction_comparison='g(u-exp(-nu*t)u0)=(8393/2903040)*A^4*B^2*C^4*t^7+O(t^8)',
                refuted='g(Q1u(t))<=0 for every actual generated-parent history',
                scope='Complete actual-flow short-time sign when ABC!=0, every fixed finite amplitude and nu>0; no quantitative common time window or all-time payment')


def amplitude_burst():
    """Check the scalar consequences of the analytic uniform local envelope.

    The Fourier jets give the common seventh-order coefficient. A local
    H20 estimate and six time derivatives supply the common remainder;
    that PDE estimate is derived in the accompanying catalogue, not by
    this finite scalar calculation.
    """
    L,nu,t,tau,CD,gamma=sy.symbols('L nu t tau CD gamma',positive=True)
    kappa=sy.Rational(13223,2903040)
    generated_lower=L**3*kappa*(L*t)**7/2
    dissipation_upper=L**2*CD*(L*t)**2
    stretching_receipt=sy.integrate(generated_lower,(t,0,tau/L))
    dissipation_receipt=sy.integrate(dissipation_upper,(t,0,tau/L))
    require(sy.simplify(stretching_receipt-L**2*kappa*tau**8/16)==0,
            'Actual amplitude and time scaling preserves the complete generated stretching receipt')
    require(sy.simplify(dissipation_receipt-L*CD*tau**3/3)==0,
            'The complete viscous receipt has one fewer amplitude power')
    threshold=8*gamma*nu*CD/(3*kappa*tau**5)
    excess=2*stretching_receipt-gamma*nu*dissipation_receipt
    require(sy.simplify(excess-L*kappa*tau**8*(L-threshold)/8)==0,
            'The unweighted zero-allowance claim fails beyond its explicit finite threshold')
    E0=sy.Rational(3,2)*L**2
    chi0=sy.exp(4*sy.sqrt(2*E0)/nu)
    require(sy.simplify(chi0-sy.exp(4*sy.sqrt(3)*L/nu))==0,
            'The actual history weight uses the full amplified original datum')
    # 1-exp(-x)<=x gives chi(t)>=chi0 exp(-4sqrt(3)tau)
    # throughout 0<=t<=tau/L. The source lower bound is nonnegative there.
    weight_floor=sy.exp(-4*sy.sqrt(3)*tau)
    weighted_excess=chi0*(2*weight_floor*stretching_receipt-gamma*nu*dissipation_receipt)
    weighted_threshold=threshold/weight_floor
    require(sy.simplify(weighted_excess-
            chi0*weight_floor*L*kappa*tau**8*(L-weighted_threshold)/8)==0,
            'Retaining the actual weight also refutes the weighted zero-allowance contract')
    require(sy.simplify((generated_lower/(nu*dissipation_upper)).subs(t,tau/L)-
            L*kappa*tau**5/(2*nu*CD))==0,
            'The pointwise generated self-stretching to dissipation ratio can be arbitrarily large')
    return dict(actual_flow='u_L(t)=L U_mu(Lt), mu=nu/L, U_mu(0)=(cos y+cos z,0,cos x)',
                analytic_premise='Common local H20 bounds for 0<=mu<=1 and six time derivatives; actual unforced full NS, not a finite-mode model',
                common_onset='g(Q1 U_mu(tau))=kappa*tau^7+O(tau^8), kappa=13223/2903040; uniform in mu',
                common_receivers='g(Q1 U_mu(tau))>=kappa*tau^7/2 and ||Delta Q1 U_mu(tau)||_2^2<=C_D*tau^2 on one fixed small interval',
                physical_interval='0<=t<=tau_star/L; choose L>=nu, and L>=tau_star/H for a prescribed positive horizon',
                original_energy='E0(L)=3L^2/2; the generated component initially vanishes',
                integrated_stretching_lower='integral g(Q1u_L)>=kappa*L^2*tau_star^8/16',
                integrated_dissipation_upper='nu*integral D(Q1u_L)<=nu*L*C_D*tau_star^3/3',
                unweighted_threshold='L>8gamma*nu*C_D/(3kappa*tau_star^5) makes 2integral g-gamma*nu*integral D positive',
                actual_weight='chi_L(0)*exp(-4sqrt(3)*tau_star)<=chi_L(t)<=chi_L(0), chi_L(0)=exp(4sqrt(3)L/nu)',
                weighted_threshold='L>8gamma*nu*C_D*exp(4sqrt(3)*tau_star)/(3kappa*tau_star^5) makes 2integral chi_L*g-gamma*nu*integral chi_L*D positive',
                pointwise_ratio_lower='g(Q1u_L(t_star))/(nu*D(Q1u_L(t_star)))>=L*kappa*tau_star^5/(2nu*C_D)',
                refuted='Any fixed-fraction zero-allowance payment for all amplitudes at this prescribed unit-band interface',
                retained='A finite full-datum allowance, a datum-selected cutoff, and arbitrary-data regularity remain possible; no blowup or infinite renewal is constructed',
                scope='Analytic actual-flow local counterexample, with exact coefficient and scalar scaling checks; no new Lean PDE theorem')


def main():
    return dict(full_projected_balance=projected_balance(),actual_aligned_source=source_history(),
                full_generated_stretching_rate=full_stretching_rate(),
                original_parent_motion_payment=parent_motion_payment(),
                original_parent_input_payment=scalar_reserve(),complete_family_onset=onset_family(),
                actual_amplitude_burst=amplitude_burst(),
                certification='Exact Fourier/symbolic identities and full interpolation; PDE inequalities and actual local remainders analytic, not new Lean theorems',
                source_sha256=hashlib.sha256(Path(__file__).read_bytes()).hexdigest())


if __name__=='__main__':
    print(json.dumps(main(),indent=2,sort_keys=True))
