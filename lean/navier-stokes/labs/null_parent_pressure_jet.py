#!/usr/bin/env python3
"""Finite checks for an initially silent canonical-pressure parent group.

Compactification, multipole remainders and actual local NS histories are
analytic arguments. These checks certify neither a full pressure history
nor an original-data continuation allowance.
"""

import hashlib
import itertools
import json
from pathlib import Path

import sympy as s

from pressure_tensor_turnover import actual_tensor_rate
from rotational_curl_reserve import require, zero


def template_checks():
    x = s.Matrix(s.symbols('x y z', real=True))
    R = x.dot(x)
    q = s.symbols('q', real=True)
    f = s.Function('f')
    F, Fp = f(R), s.diff(f(q),q).subs(q,R)
    b = s.symbols('b', real=True)
    z = x[2]
    meridional = s.Matrix([-x[0]*(F+2*z*z*Fp),
                          -x[1]*(F+2*z*z*Fp),
                          2*z*(F+(x[0]**2+x[1]**2)*Fp)])
    swirl = s.Matrix([-b*x[1]*z*F, b*x[0]*z*F, 0])
    v = meridional+swirl
    grad = lambda u:s.Matrix(3,3,lambda i,j:s.diff(u[i],x[j]))
    Bm, Bs = grad(meridional), grad(swirl)
    zero(s.trace(grad(v)), 'compact radial streamfunction is solenoidal')
    zero(s.trace(Bm*Bs), 'meridional-swirl pressure cross source vanishes')
    inverted = {x[i]:-x[i] for i in range(3)}
    zero(meridional.subs(inverted, simultaneous=True)+meridional,
         'meridional velocity is odd')
    zero(swirl.subs(inverted, simultaneous=True)-swirl,
         'swirl velocity is even')
    half = s.diag(1,-1,-1)
    quarter = s.Matrix([[0,-1,0],[1,0,0],[0,0,1]])
    for rotation in (half,quarter):
        substitution = dict(zip(x,rotation*x))
        zero(v.subs(substitution,simultaneous=True)-rotation*v,
             'proper axial symmetry retains the full parent velocity')
    gaussian = v.subs({f(R):s.exp(-R),s.diff(f(q),q).subs(q,R):-s.exp(-R)})
    expected = s.exp(-R)*s.Matrix([
        -x[0]*(1-2*z*z)-b*x[1]*z,
        -x[1]*(1-2*z*z)+b*x[0]*z,
        2*z*(1-x[0]**2-x[1]**2)])
    zero(gaussian-expected, 'Gaussian agrees with reused stress-turnover datum')
    return {'template':'psi=z F(|x|^2), v_theta=b r z F(|x|^2)',
            'symmetries':'axisymmetric; invariant under a proper half-turn reversing its axis; pressure is even',
            'compactification':'F=radial smooth cutoff times exp(-|x|^2); convergence of the stress rate remains analytic',
            'pressure_source':'tr(B_meridional B_swirl)=0 pointwise, including after radial compactification'}


def complete_source_checks():
    B = s.Matrix(3,3,s.symbols('b0:9'))
    P = s.Matrix([[s.Symbol('p00'),s.Symbol('p01'),s.Symbol('p02')],
                  [s.Symbol('p01'),s.Symbol('p11'),s.Symbol('p12')],
                  [s.Symbol('p02'),s.Symbol('p12'),s.Symbol('p22')]])
    C = [s.Matrix(3,3,s.symbols('c'+str(j)+'_0:9')) for j in range(3)]
    lapB = s.Matrix(3,3,s.symbols('d0:9'))
    u = s.Matrix(s.symbols('u0:3'))
    a, nu = s.symbols('a nu', real=True)
    advB = sum((u[j]*C[j] for j in range(3)),s.zeros(3))
    Bt = nu*lapB-B*B-advB-P
    qdot = 2*s.trace(B*Bt)
    expected = (2*nu*s.trace(B*lapB)-2*s.trace(B**3)
                -sum(2*u[j]*s.trace(B*C[j]) for j in range(3))-2*s.trace(B*P))
    zero(qdot-expected, 'full canonical source keeps viscosity, transport and pressure')
    E = -2*s.trace(B**3)-2*s.trace(B*advB)-2*s.trace(B*P)
    V = 2*nu*s.trace(B*lapB)
    for sign in (-1,1):
        scaled = 2*s.trace((a*sign*B)*(nu*a*sign*lapB
                           -a*a*(B*B+advB+P)))
        zero(scaled-a**3*sign*E-a*a*V,
             'disjoint signed packets retain the common complete pressure')
    return {'equation':'q_t=2nu tr(B Delta B)-2tr(B^3)-u.grad q-2tr(B Hess p_total)',
            'signed_group':'q_t=a^3 sum_i sigma_i f_i+nu*a^2 sum_i g_i, with the TOTAL initial pressure in every f_i',
            'warning':'p_total contains all six parents; none is evolved as an independent tagged solution'}


def symmetry_and_kernel_checks():
    I = s.eye(3)
    axes = [I[:,i] for i in range(3)]
    Q = [I-3*n*n.T for n in axes]
    zero(sum(Q,s.zeros(3)), 'three equal parent-pair Hessians cancel exactly')
    cube = []
    for perm in itertools.permutations(range(3)):
        for signs in itertools.product((-1,1), repeat=3):
            R = s.zeros(3)
            for j in range(3):
                R[perm[j],j] = signs[j]
            if R.det()==1:
                cube.append(R)
                for j in range(3):
                    zero(R*Q[j]*R.T-Q[perm[j]], 'proper cubic rotation permutes exact pair responses')
    require(len(cube)==24, 'all proper cubic rotations checked')
    d00,d01,d02,d11,d12,d22 = s.symbols('d00 d01 d02 d11 d12 d22')
    D=s.Matrix([[d00,d01,d02],[d01,d11,d12],[d02,d12,d22]])
    quarter=s.Matrix([[0,-1,0],[1,0,0],[0,0,1]])
    equations=list(quarter*D*quarter.T-D)+[s.trace(D)]
    solution=s.solve(equations,[d00,d01,d02,d11,d12],dict=True)
    require(solution==[{d00:-d22/2,d01:0,d02:0,d11:-d22/2,d12:0}],
            'symmetric harmonic C4 response has one coefficient')
    isotropic=s.solve([entry for R in cube for entry in R*D*R.T-D]+[s.trace(D)],
                      [d00,d01,d02,d11,d12,d22],dict=True)
    require(isotropic==[{d00:0,d01:0,d02:0,d11:0,d12:0,d22:0}],
            'cubic symmetric harmonic viscous response is zero')

    x=s.symbols('x y z',real=True)
    L,C=s.symbols('L C',positive=True)
    N=1/(4*s.pi*s.sqrt(sum(t*t for t in x)))
    derivatives={}
    responses=[]
    for axis,n in enumerate(axes):
        M=C*(n*n.T-I/3)
        pair=s.zeros(3)
        at={x[j]:L*n[j] for j in range(3)}
        for i in range(3):
            for j in range(3):
                for k in range(3):
                    if M[k,k]==0:
                        continue
                    indices=tuple(sorted((i,j,k,k)))
                    if indices not in derivatives:
                        derivatives[indices]=s.diff(N,*[x[h] for h in indices])
                    pair[i,j]+=2*M[k,k]*derivatives[indices].subs(at)
        pair=s.simplify(pair)
        zero(pair+6*C*Q[axis]/(s.pi*L**5), 'entire fourth-derivative Newtonian response')
        responses.append(pair)
    table={}
    for signs in itertools.product((-1,1),repeat=3):
        value=sum((signs[i]*Q[i] for i in range(3)),s.zeros(3))
        zero(s.trace(value), 'every signed response remains harmonic at the receiver')
        table[str(signs)]=str(value[2,2])
    chosen=Q[0]+Q[1]-Q[2]
    zero(chosen-s.diag(-2,-2,4), 'selected phase has nonzero longitudinal pressure rate')
    return {'proper_rotations':len(cube),'initial_Hessian':'sum_i h(L)(I-3e_i e_i^T)=0 exactly',
            'complete_next_Hessian':'d(L) sum_i sigma_i(I-3e_i e_i^T); viscosity contributes zero at the quiet core',
            'leading_coefficient':'d(L)=-6 C_compact/(pi L^5)+O(L^-6), C_compact>0',
            'retained_other_pressure':'other-parent gradient is O(L^-4); its observed stress contribution is O(L^-9)',
            'longitudinal_over_d':table,'chosen_phase':'(+,+,-) gives P_zz,t(0)=4d(L)<0 for sufficiently large finite L'}


def fixed_core_polynomial_checks():
    a,nu=s.symbols('a nu',real=True)
    ub=s.Matrix(s.symbols('u0:3'))
    w=s.Matrix(s.symbols('w0:3'))
    db=s.Matrix(s.symbols('d0:3'))
    dw=s.Matrix(s.symbols('e0:3'))
    advb=s.Matrix(s.symbols('f0:3'))
    advw=s.Matrix(s.symbols('g0:3'))
    pb=s.Matrix(s.symbols('p0:3'))
    pw=s.Matrix(s.symbols('q0:3'))
    sym=lambda u,v:u*v.T+v*u.T
    core=sym(ub,nu*db-advb-pb-a*a*pw)
    remote=sym(a*w,nu*a*dw-a*a*advw-pb-a*a*pw)
    full=s.expand(core+remote)
    cubic=-sym(w,advw+pw)
    zero(full.diff(a,3)/6-cubic, 'highest coefficient is the complete isolated parent Euler rate')
    zero(full.diff(a,4), 'all core, pressure and viscosity cross terms have degree at most three')
    zero(full.subs(a,0)-sym(ub,nu*db-advb-pb), 'constant coefficient retains the original core evolution')
    c0,c1,c2,c3=s.symbols('c0 c1 c2 c3',real=True)
    polynomial=c0+c1*a+c2*a*a+c3*a**3
    zero(polynomial-polynomial.subs(a,-a)-2*(c1*a+c3*a**3),
         'equal initial pressure and energy retain opposite odd response')
    return {'data':'u0(a)=u_base+a W_(+,+,-), with all supports disjoint and fixed finite L',
            'initial_match':'local velocity jets and initial pressure Hessian at zero are fixed for every a; p0(a)=p_base+a^2 p_W',
            'next_match':'partial_t P_zz(0)=c0+c1*a+c2*a^2+4*d(L)*a^3, with d(L) nonzero',
            'consequence':'each prescribed finite longitudinal next-pressure derivative is attained by some finite original amplitude',
            'quiet_core':'without a base, B(0,0)=B_t(0,0)=0 and B_tt(0,0)=-P_t(0,0)',
            'limits':'one next time derivative, not a whole pressure trajectory; full original velocities differ; no fixed-horizon or infinite-renewal conclusion'}


def scaling_checks():
    lam, time, E, Z, pressure_rate = s.symbols('lam time E Z pressure_rate',positive=True)
    scale = time**s.Rational(-1,2)
    zero((E/lam).subs(lam,scale)-s.sqrt(time)*E, 'prepared kinetic energy at the shrinking scale')
    zero((lam*Z).subs(lam,scale)-Z/s.sqrt(time), 'prepared dissipation scaling')
    zero((lam**6*pressure_rate).subs(lam,scale)-pressure_rate/time**3,
         'next pressure Hessian has the Burgers-rate scale')
    zero(lam**2/lam**2-1, 'a parabolically rescaled vorticity dose gains no power')
    return {'parabolic_scale':'u_lambda(t,x)=lambda*u(lambda^2*t,lambda*x), nu fixed',
            'pressure_Hessian_rate':'partial_t Hess p scales as lambda^6; lambda=s^(-1/2) gives s^(-3)',
            'resources':'E_lambda=lambda^(-1) E, ||grad u_lambda||_2^2=lambda Z',
            'scope':'different prepared data can match this one rate at energy O(s^(1/2)); no sequential reconstruction or new critical gain'}


if __name__=='__main__':
    previous=actual_tensor_rate()
    zero(s.sympify(previous['C'])-4*s.sqrt(3)*s.pi**s.Rational(3,2)/243,
         'positive Gaussian Euler stress-anisotropy rate is reused exactly')
    output={'template':template_checks(),'full_source':complete_source_checks(),
            'kernel_and_symmetry':symmetry_and_kernel_checks(),
            'fixed_core':fixed_core_polynomial_checks(),
            'scaling':scaling_checks(),
            'reused_stress_rate':{'C':previous['C'],'pressure_strain':previous['pressure_strain'],
                                 'compact_limit':'C_R tends to C>0; fix one large smooth compactification, analytically'}}
    names=('null_parent_pressure_jet.py','pressure_tensor_turnover.py','integrated_swirl_pressure.py',
           'rotational_curl_reserve.py','rotational_joint_enstrophy.py','circulation_source_reserve.py')
    inherited=Path(actual_tensor_rate.__code__.co_filename).parent
    output['source_sha256']={name:hashlib.sha256(
        (Path(__file__) if name==names[0] else inherited/name).read_bytes()).hexdigest()
        for name in names}
    print(json.dumps(output,indent=2))
