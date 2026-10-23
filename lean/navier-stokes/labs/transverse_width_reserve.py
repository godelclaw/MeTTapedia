#!/usr/bin/env python3
"""Test an optimized transverse-width reserve on actual unforced NS.

For a real even scalar Fourier weight a(k), retain the full source
N(u)=-Pi div(u tensor u). The quadratic inventory has the exact law
 Q_a'+2nu sum a(k)|k|^2|u_k|^2
     =2 Re sum a(k) conjugate(u_k).N_k.
At every amplitude a universal monotone scalar quadratic inventory must
have zero Euler production: the cubic production changes sign under
u->-u whereas viscosity is quadratic. An arbitrary planar triad forces
its weights to agree on any two nonparallel modes, hence on every nonzero
mode. This statement concerns fixed scalar weights, not matrix-valued
helicity, data-adaptive/history reserves or all nonlinear functionals.

Rotating the axis does not remove the concrete obstruction below. Put
 C=sum (k tensor k)/|k| |u_k|^2, M=tr C,
 W*=min_|n|=1 (M-n.C.n)=M-lambda_max(C).
A proper-cube-equivariant, genuinely3D periodic field has C=(M/3)I.
This is a global spectral tensor, not pointwise vorticity isotropy.
The full unforced equation preserves that symmetry, so W*=2M/3 on its
actual local history. Its exact initial transverse production is positive
at every axis at positive viscosity; the opposite shared phase has the
same entire scalar spectrum and opposite Euler production. Every pressure
and generated source mode is retained, not a Galerkin evolution.

The analytic triad classification, local PDE consequences and Schwartz
localization to R3 are not new Lean certificates. These tests reject a
memoryless width payment, not an original-full-datum phase/history
payment, repeated-renewal control or unforced regularity.

Background: energy/helicity invariants are classical; Serre's local
first-order classification, doi:10.1016/0167-2789(84)90273-2, has a
separate scope from the scalar nonlocal Fourier argument here. The
low-mode/dissipation-scale distinction is developed in Cheskidov--Shvydkoy,
arXiv:1102.1944. No arbitrary-data estimate or novelty claim is made.
"""
import itertools
import json
from math import isqrt

import sympy as s
import pressure_history_source as f
import closed_parent_forecast as c
import shared_plane_history as h


def require(ok,label):
    if not ok:
        raise ArithmeticError(label)


def zero(value,label):
    require(s.simplify(s.expand(value))==0,(label,value))


def modes(u):
    return set().union(*u)


def rational(value):
    return s.Rational(value)


def square(values):
    return sum(rational(z.x*z.x+z.y*z.y) for z in values)


def coefficient(u,k):
    return [row.get(k,f.ZERO) for row in u]


def real_inner(a,b):
    return sum(rational(x.x*y.x+x.y*y.y) for x,y in zip(a,b))


def wave(k,v,sine=False):
    return h.waves([(tuple(k),tuple(v),not sine)])


def triad(k,l):
    K,L=s.Matrix(k),s.Matrix(l)
    normal=K.cross(L)
    require(normal.dot(normal)>0,'nonparallel initial parents')
    advector=L-K*K.dot(L)/K.dot(K)
    target=K+L
    u=[f.add(*z) for z in zip(wave(k,advector),wave(l,normal),wave(target,normal,True))]
    N,P=c.nonlinear(u)
    require(not P,'the planar calibration has zero pressure, not dropped pressure')
    rates={}
    for key in modes(u):
        rates[key]=2*real_inner(coefficient(u,key),coefficient(N,key))
    expected=s.simplify(advector.dot(L)*normal.dot(normal)/2)
    require(expected>0,'strict triadic exchange')
    aK,aL,aM=s.symbols('aK aL aM',real=True)
    label={tuple(k):aK,tuple(-z for z in k):aK,tuple(l):aL,tuple(-z for z in l):aL,
           tuple(target):aM,tuple(-z for z in target):aM}
    work=sum(label[q]*v for q,v in rates.items())
    zero(work-expected*(aM-aL),'exact arbitrary-weight transfer between the other two modes')
    zero(sum(rates.values()),'the entire actual Euler energy transfer cancels')
    return dict(k=k,l=l,m=list(map(int,target)),coefficient=str(expected),weighted_source=str(s.expand(work)),
                full_source_modes=len(modes(N)),source_pressure_modes=len(P))


def parity(p):
    return (-1)**sum(p[i]>p[j] for i in range(3) for j in range(i+1,3))


def rotations():
    return [(p,signs) for p in itertools.permutations(range(3))
            for signs in itertools.product([-1,1],repeat=3)
            if parity(p)*signs[0]*signs[1]*signs[2]==1]


def cube_rotate(u,permutation,signs):
    out=[{},{},{}]
    for k in modes(u):
        q=tuple(signs[j]*k[permutation[j]] for j in range(3))
        for j in range(3):
            value=signs[j]*u[permutation[j]].get(k,f.ZERO)
            if value:out[j][q]=value
    return out


def datum():
    # Integer frequency dilation of a rational proper rotation of a
    # positive critical triad; no amplitude or phase is optimized later.
    R=s.Matrix([[-61,2,62],[58,-29,58],[22,82,19]])
    den=87
    require(R.T*R==den**2*s.eye(3) and R.det()==den**3,'proper rational rotation')
    base=h.waves([((3,0,0),(0,1,0),False),((0,4,0),(0,0,1),True),
                  ((3,4,0),(0,0,-1),True)])
    moved=[{},{},{}]
    for k in modes(base):
        q=tuple(R*s.Matrix(k))
        for i in range(3):
            value=sum((f.QQ_I(s.Rational(R[i,j],den))*base[j].get(k,f.ZERO)
                       for j in range(3)),f.ZERO)
            if value:moved[i][q]=value
    group=rotations();require(len(group)==24,'the complete proper cube group')
    images=[cube_rotate(moved,p,signs) for p,signs in group]
    u=[f.clean(f.add(*(v[j] for v in images))) for j in range(3)]
    for p,signs in group:
        for a,b in zip(cube_rotate(u,p,signs),u):
            f.equal(a,b,'the same full vector field, not only the scalar spectrum, is cube-equivariant')
    require(len(modes(u))==144 and s.Matrix(list(modes(u))).rank()==3,'genuinely3D full input')
    f.equal(f.trace(f.jac(u)),{},'full initial incompressibility')
    require((0,0,0) not in modes(u),'normalized mean-zero periodic datum')
    return u


def full_pressure(u,N,P):
    # Independent conservative stress divergence followed by the full
    # frequency Leray projector, including every off-input output.
    stress=[[f.mul(u[i],u[j]) for j in range(3)] for i in range(3)]
    all_modes=set().union(*(z for row in stress for z in row),*N)
    pressure_pair=s.Integer(0)
    for k in all_modes:
        kk=sum(q*q for q in k)
        rhs=[-f.II*sum((k[j]*stress[i][j].get(k,f.ZERO) for j in range(3)),f.ZERO)
             for i in range(3)]
        expected=rhs if not kk else [z-k[i]*sum((k[j]*rhs[j] for j in range(3)),f.ZERO)/kk
                                     for i,z in enumerate(rhs)]
        require(expected==coefficient(N,k),'entire conservative source and canonical Leray projection agree')
        require(sum((k[i]*N[i].get(k,f.ZERO) for i in range(3)),f.ZERO)==f.ZERO,'every source output is solenoidal')
        if k in modes(u):
            term=real_inner(coefficient(u,k),[f.II*q*P.get(k,f.ZERO) for q in k])
            zero(term,'pressure work is zero at EACH input mode, before any scalar Fourier weight')
            pressure_pair+=term
    zero(pressure_pair,'canonical pressure cancels only after the actual full solenoidal pairing')
    return dict(full_velocity_modes=len(modes(u)),full_source_modes=len(modes(N)),
                full_pressure_modes=len(P),full_stress_modes=len(all_modes),every_output_retained=True,
                independent_conservative_source=True)


def critical_tensors(u,N):
    C=s.zeros(3);T=s.zeros(3);D=s.zeros(3)
    E=Z=transfer=s.Integer(0)
    for k in modes(u):
        square_radius=sum(q*q for q in k);radius=isqrt(square_radius)
        require(radius*radius==square_radius and radius>0,'exact nonzero integer input lengths')
        vector=s.Matrix(k);a=coefficient(u,k);b=coefficient(N,k)
        e=square(a);rate=2*real_inner(a,b)
        C+=vector*vector.T*e/radius
        T+=vector*vector.T*rate/radius
        D+=vector*vector.T*e*radius
        E+=e;Z+=square_radius*e;transfer+=rate
    zero(transfer,'full nonlinear kinetic energy cancellation')
    require(C==4176*s.eye(3) and T==121104*s.eye(3) and D==568946592*s.eye(3),
            'full current tensor, cubic production and viscous tensor')
    M=s.trace(C);L=s.trace(D)
    require((E,Z,M,L)==(36,4541400,12528,1706839776),'exact full physical resources')
    rows=[]
    for nu,amplitude in [(s.Rational(1,16384),s.Integer(1)),(s.Integer(1),s.Integer(10000))]:
        for phase in [1,-1]:
            derivative=phase*amplitude**3*T-2*nu*amplitude**2*D
            width_prime=s.Rational(2,3)*s.trace(derivative)
            require((width_prime>0) if phase==1 else (width_prime<0),'opposite actual best-axis width trends')
            zero(width_prime-2*derivative[0,0],'all axes have the same signed transverse rate')
            energy_prime=-2*nu*amplitude**2*Z
            require(energy_prime<0,'kinetic energy decreases on BOTH actual histories')
            rows.append(dict(nu=str(nu),amplitude=str(amplitude),shared_phase=phase,
                             best_axis_width_prime=str(width_prime),kinetic_energy_prime=str(energy_prime)))
    amp,nu,a,b=s.symbols('amp nu a b',positive=True)
    derivative=-2*nu*a*amp**2*Z+b*(2*amp**3*T[0,0]-4*nu*amp**2*D[0,0])
    zero(s.expand(derivative).coeff(amp,3)-2*b*T[0,0],'positive cubic work defeats fixed energy/width coefficients')
    return dict(E=str(E),Z=str(Z),critical_M=str(M),critical_L=str(L),C=str(C),Euler_T=str(T),viscous_D=str(D),
                exact_best_axis_law='W*=2M/3; Wprime+(4nu/3)L=(2/3)Pcrit=(8/3)J',rows=rows,
                phase_twins_same_entire_scalar_spectrum=True,one_repeating_or_singular_history_constructed=False)


def scalar_inventory_scope():
    A,nu,P,D=s.symbols('A nu P D',real=True)
    plus=A**3*P-2*nu*A**2*D
    minus=-A**3*P-2*nu*A**2*D
    zero(plus-minus-2*A**3*P,'actual opposite-phase cubic term with the same viscous cost')
    return dict(weight_class='fixed real-even scalar a(k) of suitable growth; constant on conjugate modes',
                classification='all-amplitude universal monotonicity implies zero Euler production, hence a(k) constant on nonzero lattice modes',
                proof='arbitrary nonparallel l,m use k=m-l, A=Pi_k l, n=k cross l; source=(A.l)|n|^2(a(m)-a(l))/2; bridge parallel modes by a third direction',
                width_stock_rejected='fixed positive combination of energy and optimized critical transverse width; more generally homogeneous C1 scalar stocks wherever the width derivative is strictly positive',
                nonhomogeneous_data_adaptive_or_history_reserves_refuted=False,
                matrix_helicity_weights_classified=False,arbitrary_initial_data_payment_refuted=False,
                force_or_Galerkin_path_used=False)



def actual_doubling(u,N,P):
    def transform(v,a):
        return [{tuple(2*j for j in k):a*z for k,z in row.items()} for row in v]
    full=transform(u,2);actual,pressure=c.nonlinear(full)
    for x,y in zip(actual,transform(N,8)):
        f.equal(x,y,'the entire u=2v(2x,4t) source remains the same uncontrolled NS equation')
    expected_pressure={tuple(2*j for j in k):4*z for k,z in P.items()}
    f.equal(pressure,expected_pressure,'full pressure obeys the same physical rescaling')
    require(c.kinetic(full)==144,'periodic energy normalization under the doubling test')
    return dict(periodic_E_factor=4,periodic_C_and_width_factor=8,
                periodic_D_and_T_factor=32,source_modes=len(modes(actual)),
                all_pressure_modes=len(pressure),same_uncontrolled_critical_transfer=True,
                arbitrary_data_problem_removed=False)


def homogeneous_width_defect():
    E,W,A,nu,Z,D,P=s.symbols('E W A nu Z D P',positive=True)
    gamma=s.symbols('gamma',real=True);F=s.Function('F')
    # Every homogeneous C1 scalar stock on E>0 is E^gamma F(W/E).
    # Differentiate this whole class directly along the actual quadratic
    # energy and cubic-minus-quadratic width rates, then normalize.
    Phi=E**gamma*F(W/E);Epart=s.diff(Phi,E);Wpart=s.diff(Phi,W)
    scaled={E:A*A*E,W:A*A*W}
    direct=(Epart.subs(scaled,simultaneous=True)*(-2*nu*A*A*Z)
            +Wpart.subs(scaled,simultaneous=True)*(A**3*P-2*nu*A*A*D))/A**(2*gamma)
    zero(direct-(A*P*Wpart-2*nu*(Z*Epart+D*Wpart)),
         'full chain rule derives the homogeneous defect, with both viscous costs retained')
    return dict(scope='C1 homogeneous Phi(E,W), at a state with partial_W Phi>0 and positive cubic width production',
                normalized_derivative='A*P*partial_W Phi-2nu*(Z*partial_E Phi+D*partial_W Phi)',
                all_amplitude_monotonicity=False,
                nonhomogeneous_original_data_or_history_reserves_excluded=False)


def main():
    u=datum();N,P=c.nonlinear(u)
    out=dict(triads=[triad(k,l) for k,l in [((1,0,0),(0,1,0)),((1,2,-1),(2,-1,3)),
                                          ((2,1,1),(-1,3,2))]],
             complete_source=full_pressure(u,N,P),physical_width=critical_tensors(u,N),
             inventory_scope=scalar_inventory_scope(),homogeneous_defect=homogeneous_width_defect(),
             actual_doubling=actual_doubling(u,N,P),
             scope=dict(new_Lean_certification=False,actual_local_unforced_PDE_consequences='analytic by local existence, equivariance and uniqueness',
                        R3_extension='analytic radial cutoff of a cube-equivariant periodic vector potential, retaining pressure through frequency-packet localization',
                        all_data_continuation_payment=False,positive_viscosity=True,
                        best_axis_escape_in_this_fixture=False,phase_history_preserved=True,
                        original_moving_observation_payment_preserved=True,
                        full_original_datum_history_reserve_refuted=False,
                        actual_unforced_blowup_constructed=False))
    print(json.dumps(out,indent=2,sort_keys=True))


if __name__=='__main__':
    main()
