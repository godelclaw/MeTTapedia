#!/usr/bin/env python3
"""Exact projective-to-row transfer and its retained coarse commutator.

Stochastic reconstruction, sphere integration by parts, PDE comparison
and actual short-time NS transfer remain analytic. The checker reuses
the existing projective geometry and physical cyclic fixture.
"""

import hashlib
import json
from pathlib import Path

import sympy as s

import projective_deformation as pd
import harmonic_strain_filter as hf


def zero(expr,label):
    if isinstance(expr,s.MatrixBase):
        if any(s.simplify(a)!=0 for a in expr):
            raise ArithmeticError(label)
    elif s.simplify(expr)!=0:
        raise ArithmeticError((label,s.simplify(expr)))


n=s.Matrix(s.symbols('n0:3',real=True))


def sphere(poly,kind):
    """Normalized spherical moments with |n3| or sign(n3) weights."""
    out=0
    for powers,coefficient in s.Poly(s.expand(poly),*n).terms():
        a,b,c=powers
        if a%2 or b%2:
            continue
        if kind=='abs':
            if c%2:
                continue
            c+=1
        elif kind=='sign':
            if not c%2:
                continue
        else:
            raise ArithmeticError('unknown spherical weight')
        out+=coefficient*s.gamma(s.Rational(a+1,2))*s.gamma(s.Rational(b+1,2))*s.gamma(
            s.Rational(c+1,2))/(2*s.pi*s.gamma(s.Rational(a+b+c+3,2)))
    return s.simplify(out)


def full_generator_and_defect():
    b=s.symbols('b0:8',real=True)
    B=s.Matrix([[b[0],b[1],b[2]],[b[3],b[4],b[5]],[b[6],b[7],-b[0]-b[4]]])
    g0,g1,g2,g3,g4=s.symbols('g0:5',real=True)
    G=s.Matrix([[g0,g1,g2],[g1,g3,g4],[g2,g4,-g0-g3]])
    alpha=n.dot(B*n)
    V=B*n-alpha*n
    gamma=n.dot(G*n)
    e=s.Matrix([0,0,1])
    zero(2*sphere(s.Integer(1),'abs')-1,'the positive cosine transform fixes one')
    zero(2*sphere(gamma,'abs')-G[2,2]/4,'trace-free quadratic cosine eigenvalue')
    probes=[s.Integer(1),n[0]*n[1],1+n[0]**2+n[1]*n[2]+2*n[2]**4]
    for probe in probes:
        C=2*sphere(probe,'abs')
        density=-V.dot(s.Matrix([s.diff(probe,z) for z in n]))+4*alpha*probe
        row=2*sphere((B.T*e).dot(n)*probe,'sign')
        zero(2*sphere(density,'abs')-row,
             'full kinetic generator intertwines with the transposed row generator')
        density_fine=density-gamma*probe
        row_fine=row-G[2,2]*C
        defect=G[2,2]*C-2*sphere(gamma*probe,'abs')
        zero(2*sphere(density_fine,'abs')-row_fine-defect,
             'coarse subtraction retains its exact angular commutator')
    zero(G[2,2]-2*sphere(gamma,'abs')-s.Rational(3,4)*G[2,2],
         'initial constant density has a nonzero coarse-subtraction defect')
    return {'positive_transform':'C g(e)=2*int_S2 |e.n|g(n)d_sigma(n), C1=1',
            'full_identity':'C[-V_B.grad g+4alpha*g]=V_(B^T).grad(Cg)+alpha(e)*Cg',
            'fine_defect':'D=2*int |e.n|[gamma(e)-gamma(n)]g(n)d_sigma',
            'constant_density':'D=(3/4)gamma(e)',
            'scope':'all trace-free B and symmetric trace-free coarse G; smooth general sphere transfer analytic'}


def row_ordering():
    a,b=s.symbols('a b',positive=True)
    B1=s.zeros(3);B1[0,1]=a
    B2=s.zeros(3);B2[1,2]=b
    F1=s.eye(3)+B1;F2=s.eye(3)+B2
    forward=F2*F1
    backward_accumulated=s.eye(3)
    for earlier in (B2,B1):
        backward_accumulated=backward_accumulated+backward_accumulated*earlier
    row=F1.T*F2.T*s.Matrix([1,0,0])
    zero(forward-backward_accumulated,'backward extension appends the earlier matrix on the right')
    zero(row-forward.T*s.Matrix([1,0,0]),'adapted row uses B transpose in the reversed clock')
    wrong=F2.T*F1.T*s.Matrix([1,0,0])
    zero(wrong-row-s.Matrix([0,0,a*b]),'wrong row ordering creates a spurious mixed component')
    K=s.Matrix(3,3,s.symbols('k0:9'))
    M=K.inv()
    # Differentiate K M=I with Kprime=-B K, using B=B1+B2.
    inverse_rate=-M*(-(B1+B2)*K)*M
    zero(inverse_rate-M*(B1+B2),'inverse backward derivative has the correct right multiplication')
    return {'backward_process':'dY=-u(t-s,Y)ds+sqrt(2nu)dW_s, Kprime=-B*K, M=K^-1',
            'physical_row':'Mprime=M*B, kprime=B^T*k; no independent angular noise',
            'classification':'finite noncommuting matrix test, not a freely prescribed NS gradient history'}


def actual_ns_defect():
    A,m=s.symbols('A m',positive=True)
    B=A*s.Matrix([[0,1,0],[0,0,1],[1,0,0]])
    Q=s.Matrix.hstack(s.Matrix([1,-1,0])/s.sqrt(2),
                      s.Matrix([1,1,-2])/s.sqrt(6),s.Matrix([1,1,1])/s.sqrt(3))
    zero(Q.T*Q-s.eye(3),'physical observation frame is orthogonal')
    zero(Q.det()-1,'physical observation frame is a proper rotation')
    rotated=Q.T*B*Q
    coarse=m*(rotated+rotated.T)/2
    zero(coarse[2,2]-m*A,'actual cyclic datum has positive coarse strain in the physical direction')
    defect=coarse[2,2]-2*sphere(n.dot(coarse*n),'abs')
    zero(defect-s.Rational(3,4)*m*A,'actual unforced initial commutator is positive')
    zero(defect.subs(A,-A)+s.Rational(3,4)*m*A,'opposite physical phase reverses the discrepancy')
    second=hf.ball(hf.kappa*hf.x[0]**2)
    zero(1-second/2-(1-hf.R**2/18),'positive filter has the exact cosine-multiplier lower bound')
    zero(s.Rational(3,4)*(1-s.Rational(1,18))-s.Rational(17,24),
         'a radius at most one gives a strict physical first-order discrepancy')
    previous=pd.actual_cyclic_jet()
    return {'datum':previous['datum'],'generated_velocity_modes':previous['generated_velocity_modes'],
            'initial_pressure_modes':previous['initial_pressure_modes'],
            'pressure_time_derivative_modes':previous['pressure_time_derivative_modes'],
            'coarse_multiplier':'m_R>=1-R^2/18>=17/18 when 0<R<=1; equality with the unit-shell multiplier only at the initial datum',
            'initial_difference':'C(g_f)(t,0,e)-W_f(t,0,e)=(3m_R*A/4)t+O(t^2), e=(1,1,1)/sqrt3',
            'actual_scope':'local periodic unforced NS, every A,nu>0; later full generated modes and pressure retained; continuum transfer analytic'}


def paid_transfer():
    t=s.symbols('t',real=True)
    clock=s.Function('clock')(t)
    W=s.Function('W')(t)
    upper=s.exp(2*clock)*W
    zero(s.diff(upper,t)-s.exp(2*clock)*s.diff(W,t)-2*s.diff(clock,t)*upper,
         'the positive comparison retains the complete transfer growth rate')
    account=hf.bellman_account()
    return {'bound':'|D(t,x,e)|<=2*||S_R(t)||infinity*C(g_f)(t,x,e), g_f>0',
            'original_payment':'HF account has int_0^T ||S_R||infinity<=J_coarse(0); 2J_coarse pays the transfer coefficient',
            'comparison':'exp(-2J0)*W_f <= C(g_f) <= exp(2J0)*W_f on every same-datum prefix',
            'sharper_direct_bound':'the direct full-row/fine-row comparison uses exp(+/-J0); this bridge is not a new gain',
            'reused_initial_price':account['initial_price'],
            'not_paid':'the fine positive moment, pressure-direction correlation and arbitrary-data continuation remain open'}


if __name__=='__main__':
    output={'generator':full_generator_and_defect(),'ordering':row_ordering(),
            'actual_NS':actual_ns_defect(),'payment':paid_transfer(),
            'reused_geometry':pd.angular_geometry()['sphere_divergence']}
    inherited=Path(pd.__file__).parent
    names=('cosine_row_transfer.py','projective_deformation.py','harmonic_strain_filter.py','mixed_parent_action.py')
    output['source_sha256']={name:hashlib.sha256((Path(__file__) if i==0 else inherited/name).read_bytes()).hexdigest()
        for i,name in enumerate(names)}
    print(json.dumps(output,indent=2))
