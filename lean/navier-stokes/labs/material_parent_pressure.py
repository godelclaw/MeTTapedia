#!/usr/bin/env python3
"""Complete actual parent feeding and the signed higher pressure defect.

Exact complete Fourier identities and actual NS time jets check the material
source, quartic balance and pressure commutator. Scalar checks certify the
constants in its original-energy payment and physical Bellman comparison.
The PDE history estimates and local actual-flow transfer are analytic in
README.md, not new Lean results. Complete higher history payment is open.
"""

from fractions import Fraction as Q
import hashlib
import json
from math import comb
from pathlib import Path

import sympy as sy

import actual_parent_pressure as ap

ag, f, c, hr = ap.ag, ap.f, ap.c, ap.hr
require, scalar = ap.require, ap.scalar


def lap(a):
    return [f.lap(row) for row in a]


def low(a):
    return ag.select(a, lambda k: 0 < k <= 2)


def high(a):
    return ag.select(a, lambda k: k > 2)


def symmetrize(a):
    for diagonal, shift in ag.cp.SYMMETRIES:
        a=c.scale(scalar(Q(1,2)),c.addv(a,ag.cp.transform(a,diagonal,shift)))
    for diagonal, shift in ag.cp.SYMMETRIES:
        hr.same(ag.cp.transform(a,diagonal,shift),a,'Complete joint spatial symmetry')
    return a


def pressure_operator(tensor):
    return f.grad(f.tensor_pressure(tensor))


def pressure_variation(a,tangent):
    return pressure_operator(ag.pm.symmetric_product(a,tangent))


def cubic_velocity(a):
    return [f.mul(f.dot(a,a),row) for row in a]


def quartic_pressure(a):
    return -Q(str(c.mean(f.dot(cubic_velocity(a),hr.pressure_gradient(a)))))


def quartic_pressure_variation(a,tangent):
    square, mixed=f.dot(a,a),f.dot(a,tangent)
    velocity=[f.add(f.scale(2,f.mul(mixed,row)),f.mul(square,drow))
              for row,drow in zip(a,tangent)]
    return -Q(str(c.mean(f.add(f.dot(velocity,hr.pressure_gradient(a)),
                             f.dot(cubic_velocity(a),pressure_variation(a,tangent))))))


def pressure_work_geometry():
    initial=ag.cc.initial((1,1,1),sine=False)
    W=c.nonlinear(initial)
    V=c.linearized(initial,W)
    T=c.addv(c.linearized(initial,V),c.scale(2,c.nonlinear(W)))
    seed=c.scale(scalar(Q(1,2)),high(V))
    euler_third=c.scale(scalar(Q(1,6)),high(T))
    viscous_third=c.scale(scalar(Q(1,6)),high(c.addv(lap(V),c.scale(-6,V))))
    require(quartic_pressure(seed)==0,'The complete time-ten pressure work cancels')
    require(quartic_pressure_variation(seed,viscous_third)==0,
            'The complete viscous time-eleven pressure work cancels')
    leading=quartic_pressure_variation(seed,euler_third)
    require(leading==Q(5958179,1620314357760)>0,
            'The complete generated pressure initially amplifies the higher quartic moment')
    Fseed=Q(str(c.mean(f.mul(f.dot(seed,seed),f.dot(seed,seed)))))
    Dseed=ap.energy(f.grad(f.dot(seed,seed)))
    require(Fseed>0 and Dseed==Q(343,36864)>0,
            'Actual local quartic and diffusion envelopes start from nonzero exact coefficients')
    rows=[]
    for nu in (Q(1),Q(2,7)):
        jets,_=ag.gp.velocity_time_jets(initial,scalar(nu),3)
        expected=[initial,c.addv(c.scale(-scalar(nu),initial),W),
                  c.addv(c.scale(scalar(nu**2),initial),c.scale(-4*scalar(nu),W),V),
                  c.addv(c.scale(-scalar(nu**3),initial),c.scale(12*scalar(nu**2),W),
                         c.scale(scalar(nu),c.addv(lap(V),c.scale(-6,V))),T)]
        for actual,predicted in zip(jets,expected):
            hr.same(actual,predicted,'Complete polynomial-in-viscosity actual time jets')
        rho=[high(j) for j in jets]
        s,q=(c.scale(scalar(Q(1,2)),rho[2]),c.scale(scalar(Q(1,6)),rho[3]))
        require(quartic_pressure(s)==0 and quartic_pressure_variation(s,q)==leading,
                'Independent actual positive-viscosity jets recover the entire pressure onset')
        rows.append(dict(nu=str(nu),pressure_work_t11=str(leading)))
    scaled,_=ag.gp.velocity_time_jets(ag.cc.initial((2,2,2),sine=False),scalar(Q(2,7)),3)
    scaled_rho=[high(j) for j in scaled]
    require(quartic_pressure_variation(c.scale(scalar(Q(1,2)),scaled_rho[2]),
                                      c.scale(scalar(Q(1,6)),scaled_rho[3]))==2**16*leading,
            'Independent actual amplitude scaling has degree sixteen')
    require(c.pairing(seed,euler_third)==0,
            'Opposite hidden higher phases have the same kinetic energy')
    phase_rows=[]
    for sign in (-1,1):
        rho=c.addv(seed,c.scale(scalar(Q(sign,128)),euler_third))
        value=quartic_pressure(rho)
        require(sign*value>0,'The complete equal-energy hidden-phase fixture is informative')
        phase_rows.append(dict(sign=sign,higher_energy=str(ap.energy(rho)),
                               pressure_work=str(value)))
    require(phase_rows[0]['higher_energy']==phase_rows[1]['higher_energy'] and
            Q(phase_rows[0]['pressure_work'])==-Q(phase_rows[1]['pressure_work']),
            'Visible parent and higher energy cannot decide signed pressure redistribution')
    return seed,euler_third,dict(pressure_work_t11=str(leading),quartic_moment_t8=str(Fseed),
          quartic_diffusion_t8=str(Dseed),actual_viscosity_jets=rows,
          equal_energy_phases=phase_rows,
          actual_local_law='P_rho(t)=lambda^16*(5958179/1620314357760)*t^11+O(t^12)',
          scope='Exact full coefficients and field fixtures; actual PDE intervals and uniform viscous comparison are analytic')


def parent_dual_geometry(shapes):
    bounds=[Q(1,2)]*3+[Q(1),Q(1),Q(1,2)]
    norms=[ap.energy(a) for a in shapes]
    require(sum(b*b/n for b,n in zip(bounds,norms))==Q(13,2),
            'The complete low-source kinetic dual bound uses the actual strain geometry')
    for i,a in enumerate(shapes):
        B=f.jac(a)
        S=ag.pm.matrix_scale(scalar(Q(1,2)),ag.pm.matrix_add(B,ag.pm.transpose(B)))
        if i in (3,4):
            for j in range(3):
                for k in range(3):
                    if j!=k:
                        f.equal(S[j][k],{},'The two genuine swirl-shape strains are diagonal')
        else:
            require(all(not S[j][j] for j in range(3)),
                    'The genuine shear-shape strain retains its two opposite eigenvalues')
            for j,k in ((0,1),(0,2),(1,2)):
                f.equal(S[j][k],f.scale(scalar(Q(1,2)),f.add(B[j][k],B[k][j])),
                        'The complete shear strain is the genuine symmetric gradient')
    return dict(strain_operator_bounds=list(map(str,bounds)),
                full_low_source_bound='||P_(<=2)N(u)||_2^2<=(13/2)E^2',
                parent_pointwise_bound='||p||_infinity^2<=12 E_p',
                scope='Exact genuine strain structure; continuum trigonometric bounds are analytic')


def actual_material_jets():
    rows=[]
    for amps,nu in (((1,1,1),Q(1)),((2,1,1),Q(2,7))):
        jets,pressures=ag.gp.velocity_time_jets(ag.cc.initial(amps,sine=False),scalar(nu),3)
        parents,higher=[low(j) for j in jets],[high(j) for j in jets]
        sources=[]
        for n in range(3):
            tensor=[[f.add(*(f.scale(comb(n,j),f.mul(higher[j][i],higher[n-j][k]))
                            for j in range(n+1))) for k in range(3)] for i in range(3)]
            b_rho=pressure_operator(tensor)
            source=low(c.addv(jets[n+1],c.scale(-scalar(nu),lap(jets[n]))))
            advection=c.addv(*(c.scale(comb(n,j),hr.adv(jets[j],parents[n-j]))
                              for j in range(n+1)))
            h=c.addv(source,advection,f.grad(pressures[n]),c.scale(-1,b_rho))
            material=c.addv(higher[n+1],*(c.scale(comb(n,j),hr.adv(jets[j],higher[n-j]))
                                        for j in range(n+1)))
            hr.same(material,c.addv(c.scale(scalar(nu),lap(higher[n])),
                                   c.scale(-1,b_rho),c.scale(-1,h)),
                    'Actual material time jets retain every moving parent and pressure derivative')
            sources.append(h)
        require(not any(sources[0]) and any(sources[1]),
                'The initially cancelling full material source is genuinely generated next')
        hr.same(sources[1],c.scale(-1,higher[2]),
                'The actual first material-source return produces the entire higher seed')
        rows.append(dict(amplitudes=amps,nu=str(nu),material_derivatives_checked=3,
                         material_source_derivative_costs=[str(ap.energy(h)) for h in sources],
                         scope='Complete actual NS jets, not a closed finite-mode trajectory'))
    return rows


def full_fixture(u,nu,label,shapes):
    for diagonal,shift in ag.cp.SYMMETRIES:
        hr.same(ag.cp.transform(u,diagonal,shift),u,'Physical fixed-space hypothesis')
    p,rho=low(u),high(u)
    N=c.nonlinear(u); Fp=low(N); Frho=high(N)
    ep,E=ap.energy(p),ap.energy(u)
    require(ap.energy(Fp)<=Q(13,2)*E*E,'Full actual low source has the stated kinetic dual price')
    reconstructed=c.addv(*(c.scale(scalar(Q(str(c.pairing(N,a)))/ap.energy(a)),a) for a in shapes))
    hr.same(Fp,reconstructed,'The entire actual low source reconstructs from its joint six-shape dual')
    for a in shapes:
        require(c.pairing(N,a)==c.mean(f.dot(u,f.matvec(f.jac(a),u))),
                'Actual source dual retains pressure cancellation and both velocity legs')
    bp,brho=hr.pressure_gradient(u),hr.pressure_gradient(rho)
    h=c.addv(Fp,hr.adv(u,p),bp,c.scale(-1,brho))
    sol=c.addv(Fp,hr.solenoidal(hr.adv(u,p)))
    grad=c.scale(-1,hr.projection(hr.adv(rho,p)))
    hr.same(h,c.addv(sol,grad),'Full material-parent source has orthogonal Helmholtz pieces')
    require(c.pairing(sol,grad)==0 and ap.energy(h)==ap.energy(sol)+ap.energy(grad),
            'Joint source norm preserves the exact orthogonal sum')
    require(ap.energy(h)<=33*E*E,'The entire internally generated parent source has a paid rate')
    rho_t=c.addv(c.scale(scalar(nu),lap(rho)),Frho)
    hr.same(c.addv(rho_t,hr.adv(u,rho)),
            c.addv(c.scale(scalar(nu),lap(rho)),c.scale(-1,brho),c.scale(-1,h)),
            'Actual higher material PDE retains all parent motion and outputs')
    s=f.dot(rho,rho)
    Fprime=4*Q(str(c.mean(f.dot(cubic_velocity(rho),rho_t))))
    M=sum(Q(str(c.mean(f.mul(s,f.dot([f.diff(a,j) for a in rho],
                                    [f.diff(a,j) for a in rho]))))) for j in range(3))
    D=ap.energy(f.grad(s))
    P=quartic_pressure(rho)
    parent=-Q(str(c.mean(f.dot(cubic_velocity(rho),h))))
    require(Fprime+4*nu*M+2*nu*D==4*P+4*parent,
            'Full quartic-energy balance retains signed own pressure and actual parent work')
    require(c.mean(f.adv(u,f.mul(s,s)))==0 and c.pairing(rho,brho)==0,
            'Transport and kinetic pressure work cancel; weighted pressure remains')
    diffusion=[[f.add(*(f.mul(f.diff(rho[i],j),f.diff(rho[k],j)) for j in range(3)))
                for k in range(3)] for i in range(3)]
    pt=pressure_variation(rho,rho_t)
    tensor=ag.pm.matrix_add(ag.pm.symmetric_product(rho,Frho),
                           ag.pm.matrix_scale(-2*scalar(nu),diffusion))
    hr.same(c.addv(pt,c.scale(-scalar(nu),lap(brho))),pressure_operator(tensor),
            'The full higher pressure evolution retains actual source and diffusion products')
    tensor_h=ag.pm.matrix_add(ag.pm.symmetric_product(rho,c.addv(brho,h)),
                             ag.pm.matrix_scale(2*scalar(nu),diffusion))
    comm=c.addv(hr.adv(u,brho),c.scale(-1,pressure_operator(ag.pm.matrix_adv(u,f.tensor(rho,rho)))))
    hr.same(c.addv(pt,hr.adv(u,brho),c.scale(-scalar(nu),lap(brho))),
            c.addv(comm,c.scale(-1,pressure_operator(tensor_h))),
            'The complete material pressure commutator cannot be silently deleted')
    return dict(label=label,nu=str(nu),energy=str(E),parent_energy=str(ep),
                actual_low_source_cost=str(ap.energy(Fp)),material_source_cost=str(ap.energy(h)),
                paid_rate=str(33*E*E),quartic_pressure_work=str(P),
                quartic_parent_work=str(parent),quartic_diffusion=str(D),
                complete_pressure_commutator_cost=str(ap.energy(comm)),
                scope='Complete polynomial-state PDE identities; no claimed reachability from the original three-mode datum')


def scalar_payment():
    E,Z,nu,horizon,L=sy.symbols('E Z nu horizon L',positive=True)
    r=33*E**2/(4*nu)
    require(sy.simplify(sy.diff(r,E)*(-2*nu*Z)+33*E**2+33*E*(Z-E))==0,
            'Actual unforced kinetic dissipation pays the entire material source')
    require(Q(33,4)**2>65,'The joint source constant is strictly below thirty-three')
    x,y,F,G=sy.symbols('x y F G',nonnegative=True)
    source=sy.Rational(13,2)*y**4+10*(2*x*x*y*y-x**4)+2*sy.sqrt(65)*x*y**3
    gap=10*(y*y-x*x)**2+2*sy.sqrt(65)*y**3*(y-x)
    require(sy.expand((sy.Rational(33,2)+2*sy.sqrt(65))*y**4-source-gap)==0,
            'The full source bound retains the correlated parent and higher energies')
    require(Q(5,8)**5*4**8*Q(3,8)**3<4**5,
            'Viscous Young pays the parent quartic work with constant four and retains two shares')
    z=sy.symbols('z',nonnegative=True)
    require(sy.expand(1+4*z**5-5*z**4-(z-1)**2*(4*z**3+3*z**2+2*z+1))==0,
            'Exact Bellman two-fifths cost inequality')
    require(sy.expand((1+z*z)/2-z-(z-1)**2/2)==0,
            'Exact Bellman linear cost inequality')
    generic=L*E**2/nu
    require(sy.simplify(sy.diff(generic,E)*(-2*nu*Z)+4*L*E**2+4*L*E*(Z-E))==0,
            'All periodic fixed interfaces have a complete material-source payment')
    require(sy.expand(4-(1+2*z+2*z*z-z**4)-
                      ((1-z*z)**2+2*(1-z)))==0,
            'The general material-source bound retains the correlated low energy')
    whole=4*L*horizon*E**2
    require(sy.simplify(-sy.diff(whole,horizon)+sy.diff(whole,E)*(-2*nu*Z)+
                        4*L*E**2+16*nu*L*horizon*E*Z)==0,
            'Whole-space finite-horizon material-source price has no Poincare hypothesis')
    return dict(original_material_price='33 E0^2/(4nu)',
        material_payment='R_M=33 E(t)^2/(4nu); R_Mprime+||h_p||_2^2<=0',
        signed_geometry_cost='a_rho=(1+F_rho)^(-3/5)[(8/5)P_rho-(4nu/5)||grad |rho|^2||_2^2]',
        physical_Bellman='V=(8/5)[S^(6/5)nu^(-3/5)(H-t)^(1/5)R_M^(4/5)+E0^(3/4)sqrt((H-t)R_M)]',
        complete_comparison='(W_rho+V)prime<=a_rho; W_rho=(1+||rho||_4^4)^(2/5)',
        OPEN='Finite original K_G BEFORE ALL same-datum prefixes with integral_0^t a_rho<=K_G',
        L4_consumer='B=1+V(0)+K_G; F_u<=8[12 E0^2+B^(5/2)-1] for the original three-mode datum',
        order_one_consumer='Z(t)<=Z0 exp[32 S^6 nu^(-7)(8[12 E0^2+B^(5/2)-1])^2 H]',
        generic_periodic_price='L_N E0^2/nu, L_N=sum_(0<|k|^2<=N)|k|^2',
        generic_whole_space_price='4 L_K H E0^2, L_K=K^5/(10pi^2)',
        stochastic_meaning='Actual common-noise sampling retains joint pressure and h_p; forward Ito has 2nu Delta rho and no independent control reconstruction',
        scope='Analytic complete physical estimates and consumers; no arbitrary higher-history payment or new Lean PDE theorem')


def main():
    shapes,_=ap.parent_shapes()
    seed,third,onset=pressure_work_geometry()
    dual=parent_dual_geometry(shapes)
    p=c.addv(*(c.scale(scalar(q),a) for q,a in
             zip((Q(2),Q(-1),Q(3,2),Q(1,3),Q(-2,5),Q(4,7)),shapes)))
    rows=[]
    for frequency in (1,4,16):
        rho=symmetrize(c.addv(c.scale(scalar(Q(1,3)),ap.wave((3*frequency,2*frequency,frequency),(2,-3,0),sine=True)),
                             c.scale(scalar(Q(1,4)),ap.wave((4*frequency,2*frequency,2*frequency),(1,-2,0),sine=True))))
        require(any(rho),'The complete symmetry-compatible higher fixture is nonzero')
        for sign in (-1,1):
            rows.append(full_fixture(c.addv(p,c.scale(sign,rho)),Q(2,7),
                                     f'actual symmetry, higher frequency {frequency}, phase {sign}',shapes))
    for sign in (-1,1):
        rho=c.addv(seed,c.scale(scalar(Q(sign,128)),third))
        rows.append(full_fixture(c.addv(p,rho),Q(1),f'quartic hidden phase {sign}',shapes))
    require(any(Q(r['complete_pressure_commutator_cost'])>0 for r in rows),
            'The retained nonlocal material pressure commutator is informative')
    require(len(set(r['energy'] for r in rows[:6]))==1,
            'The increasingly oscillatory informative fixtures have the same original price')
    return dict(parent_dual_geometry=dual,complete_material_fixtures=rows,
                actual_signed_pressure_onset=onset,actual_material_time_jets=actual_material_jets(),
                payment_and_consumer=scalar_payment(),
                certification='Exact full Fourier identities, actual jets and scalar certificates; general PDE and stochastic consequences are analytic, not new Lean results',
                source_sha256=hashlib.sha256(Path(__file__).read_bytes()).hexdigest())


if __name__=='__main__':
    print(json.dumps(main(),indent=2,sort_keys=True))
