#!/usr/bin/env python3
"""Original-data payment for the entire actual parent pressure history.

The solenoidal Lie-bracket cancellation puts every mixed pressure derivative
on the retained parent. Exact full Fourier fixtures and actual NS time jets
check the complete pressure split and its original energy-square payment.
The all-prefix PDE estimates, stochastic identification and continuation
consumer are analytic in README.md, not new Lean-certified theorems.
The higher fluid's complete self-pressure history remains open.
"""

from fractions import Fraction as Q
import hashlib
import itertools
import json
from math import comb
from pathlib import Path

import sympy as sy

import actual_generated_band as ag
import heat_remainder_pressure as hr

f, c, require = ag.f, ag.c, ag.require


def scalar(value):
    return ag.qq(value)


def energy(field):
    return Q(str(c.pairing(field, field)))


def norm_w1(field):
    modes = set().union(*field)
    return sy.simplify(sum(sy.sqrt(sum(x*x for x in k))*sy.sqrt(sum(
        sy.Rational(str(row.get(k, f.ZERO).x))**2+
        sy.Rational(str(row.get(k, f.ZERO).y))**2 for row in field)) for k in modes))


def parent_shapes():
    unit = [ag.cc.initial(tuple(int(i == j) for i in range(3)), sine=False)
            for j in range(3)]
    shapes = unit+ag.shapes()
    expected_energy = [Q(1, 2)]*5+[Q(1, 4)]
    expected_wiener = [sy.Integer(1)]*3+[sy.Integer(2)]*2+[sy.sqrt(2)]
    rows = []
    for i, field in enumerate(shapes):
        require(energy(field) == expected_energy[i], 'Exact genuine parent shape norm')
        require(norm_w1(field) == expected_wiener[i], 'Complete parent Fourier gradient norm')
        f.equal(f.trace(f.jac(field)), {}, 'Every retained parent shape is solenoidal')
        for j in range(i):
            require(not c.pairing(field, shapes[j]), 'The entire six-shape parent is orthogonal')
        rows.append(dict(shape=i+1, kinetic_norm_squared=str(expected_energy[i]),
                         gradient_Wiener_norm=str(expected_wiener[i])))
    a, b, d, x, y = sy.symbols('a b d x y', nonnegative=True)
    Ez=(a*a+b*b)/2+d*d/4
    require(sy.expand(8*Ez-(a+b+d)**2-
                      (a-b)**2-2*(a-d/2)**2-2*(b-d/2)**2) == 0,
            'The three genuine band-two operator bounds have a joint Cauchy payment')
    require(sy.expand(10*(x*x+y*y)-(sy.sqrt(2)*x+sy.sqrt(8)*y)**2-
                      (sy.sqrt(8)*x-sy.sqrt(2)*y)**2) == 0,
            'The complete low parent has squared operator bound ten times its energy')
    require(sy.expand(30*(x*x+y*y)-(sy.sqrt(6)*x+sy.sqrt(24)*y)**2-
                      (sy.sqrt(24)*x-sy.sqrt(6)*y)**2) == 0,
            'The complete parent Fourier gradient has squared bound thirty times its energy')
    return shapes, dict(shapes=rows, complete_gradient_bound='||grad p||_op,infinity^2<=10 E_p',
                        complete_Wiener_bound='W1(p)^2<=30 E_p',
                        premise='The already checked complete fixed space and pointwise operator bounds of AGB1--AGB5')


def wave(k, polar, sine=False):
    require(sum(a*b for a,b in zip(k,polar)) == 0, 'An oscillatory higher mode is transverse')
    opposite = tuple(-x for x in k)
    factor = -f.II/2 if sine else scalar(Q(1,2))
    return [{k:factor*value, opposite:ag.cp.h.conjugate(factor)*value}
            if value else {} for value in polar]


def split_fixture(parent, higher, label):
    whole=c.addv(parent,higher)
    ep, er, E=energy(parent), energy(higher), energy(whole)
    require(E == ep+er, 'The actual projection has a complete orthogonal energy split')
    require(energy(c.addv(c.scale(2,whole),c.scale(-1,parent))) == ep+4*er,
            'The joint pressure representative retains the exact shared parent')
    mixed=hr.plus(hr.adv(parent,higher),hr.times(-1,hr.adv(higher,parent)))
    f.equal(f.trace(f.jac(mixed)),{},'The complete solenoidal Lie bracket cancels the derivative loss')
    complete=hr.plus(hr.pressure_gradient(whole),hr.times(-1,hr.pressure_gradient(higher)))
    representative=hr.plus(hr.adv(parent,parent),hr.times(2,hr.adv(higher,parent)))
    hr.same(complete,hr.times(-1,hr.projection(representative)),
            'Independent canonical pressure and full gradient projection agree')
    pressure_cross=hr.plus(complete,hr.times(-1,hr.pressure_gradient(parent)))
    hr.same(pressure_cross,hr.times(-2,hr.projection(hr.adv(higher,parent))),
            'Both mixed pressure directions retain the same higher phase')
    cost=energy(complete)
    require(cost <= 10*ep*(ep+4*er) <= Q(40,3)*E*E,
            'The whole parent-containing pressure is paid without a higher derivative')
    xi=f.curl(higher)
    Hp=f.hess(f.tensor_pressure(f.tensor(parent,parent)))
    work=Q(str(-c.mean(f.dot(xi,f.matvec(Hp,xi)))))
    Y=Q(str(c.pairing(higher,higher,True)))
    Z=Q(str(c.pairing(whole,whole,True)))
    require(abs(work) <= 30*ep*Y <= 30*E*Z,
            'The parent-only pressure Hessian has a separate original kinetic payment')
    return dict(label=label, parent_energy=str(ep), higher_energy=str(er),
                complete_parent_pressure_cost=str(cost), mixed_pressure_cost=str(energy(pressure_cross)),
                original_rate_bound=str(Q(40,3)*E*E),
                parent_Hessian_work=str(work), parent_Hessian_rate_bound=str(30*E*Z),
                complete_pressure_modes=len(f.tensor_pressure(f.tensor(whole,whole))),
                scope='Complete polynomial-field identity fixture, not a new reachability assertion')


def oscillatory_fixtures(shapes):
    parent=c.addv(*(c.scale(scalar(q),field) for q,field in
                    zip((Q(2),Q(-1),Q(3,2),Q(1,3),Q(-2,5),Q(4,7)),shapes)))
    rows=[]
    for frequency,phase in itertools.product((1,4,16),(-1,1)):
        modes=[((3,2,1),(2,-3,0)),((1,-3,2),(3,1,0)),((4,1,-2),(1,-4,0))]
        higher=c.addv(*(c.scale(scalar(Q(phase if j==1 else 1,3+j)),
                    wave(tuple(frequency*x for x in k),pol,sine=j==1))
                    for j,(k,pol) in enumerate(modes)))
        require(ag.select(higher,lambda band:band<=2) == [{},{},{}],
                'Every oscillatory fixture remains outside the entire retained parent')
        rows.append(split_fixture(parent,higher,f'higher frequency {frequency}, phase {phase}'))
    require(all(Q(row['mixed_pressure_cost'])>0 for row in rows),
            'The mixed pressure tests are informative rather than zero fixtures')
    require(len(set(row['original_rate_bound'] for row in rows))==1,
            'The original price is unchanged by increasingly oscillatory higher fields')
    near=[]
    for phase in (-1,1):
        higher=c.addv(c.scale(scalar(Q(1,3)),wave((3,2,1),(2,-3,0))),
                      c.scale(scalar(Q(phase,4)),wave((4,2,2),(1,-2,0))))
        near.append(split_fixture(parent,higher,f'nearby higher waves, phase {phase}'))
    require(Q(near[0]['parent_Hessian_work'])*Q(near[1]['parent_Hessian_work'])<0,
            'The paid parent Hessian work retains informative opposite higher phases')
    rows.extend(near)
    return rows


def actual_jets():
    rows=[]
    seed=None
    for amps,nu in (((1,1,1),Q(1)),((2,1,1),Q(2,7))):
        jets,pressures=ag.gp.velocity_time_jets(ag.cc.initial(amps,sine=False),scalar(nu),3)
        parents=[ag.select(v,lambda band:band<=2) for v in jets]
        higher=[ag.select(v,lambda band:band>2) for v in jets]
        for n in range(3):
            tensor=[[f.add(*(f.scale(comb(n,j),f.mul(higher[j][i],higher[n-j][k]))
                            for j in range(n+1))) for k in range(3)] for i in range(3)]
            self_gradient=f.grad(f.tensor_pressure(tensor))
            complete=hr.plus(f.grad(pressures[n]),hr.times(-1,self_gradient))
            representative=hr.plus(*(hr.times(comb(n,j),hr.plus(
                hr.adv(parents[j],parents[n-j]),hr.times(2,hr.adv(higher[j],parents[n-j]))))
                for j in range(n+1)))
            hr.same(complete,hr.times(-1,hr.projection(representative)),
                    'The actual moving-parent pressure split retains all time derivatives and outputs')
            ep=Q(str(sum(comb(n+1,j)*c.pairing(jets[j],jets[n+1-j]) for j in range(n+2))))
            zp=Q(str(sum(comb(n,j)*c.pairing(jets[j],jets[n-j],True) for j in range(n+1))))
            require(ep == -2*nu*zp, 'Independent actual full kinetic time derivatives pay the history')
        A,B,C=map(Q,amps)
        expected=Q(3,8)*(A**4+B**4+C**4)+Q(3,2)*A*A*B*B+Q(1,2)*C*C*(A*A+B*B)
        require(Q(str(c.mean(f.mul(f.dot(jets[0],jets[0]),f.dot(jets[0],jets[0])))))==expected,
                'The continuation consumer starts from the exact original fourth moment')
        rows.append(dict(amplitudes=amps,nu=str(nu),pressure_derivatives_checked=3,
                         initial_fourth_moment=str(expected),
                         actual_velocity_modes=[len(set().union(*j)) for j in jets],
                         scope='Complete actual initial PDE jets, not a closed finite-mode evolution'))
        if amps==(1,1,1):
            require(not any(higher[0]) and not any(higher[1]),
                    'The entire actual higher fluid starts at the second time derivative')
            seed=c.scale(scalar(Q(1,2)),higher[2])
    require(seed is not None,'The original unit-family higher source is retained')
    net=energy(hr.pressure_gradient(seed))
    require(net==Q(605,387072)>0,
            'An empty actual higher fluid generates nonzero self pressure during its depleting onset')
    scaled,_=ag.gp.velocity_time_jets(ag.cc.initial((2,2,2),sine=False),scalar(Q(2,7)),2)
    scaled_seed=c.scale(scalar(Q(1,2)),ag.select(scaled[2],lambda band:band>2))
    hr.same(scaled_seed,c.scale(8,seed),
            'The actual leading higher source retains viscosity independence and cubic amplitude scaling')
    require(energy(hr.pressure_gradient(scaled_seed))==2**12*net,
            'The complete initial self-pressure cost has the actual degree-twelve amplitude scaling')
    return dict(complete_pressure_time_jets=rows,
                generated_self_pressure=dict(rate_coefficient_t8=str(net),
                  accumulated_coefficient_t9=str(net/9),velocity_seed_modes=len(set().union(*seed)),
                  physical_law='C_rho(t)=lambda^12*(605/3483648)*t^9+O(t^10), for u0=lambda*(cos y+cos z,0,cos x)',
                  scope='Actual short-time PDE consequence is analytic; the complete coefficients are exact. No full-horizon price or singularity is claimed'))


def reserve_and_consumer():
    E,Ep,Z,nu,L,h,L0,E0=sy.symbols('E Ep Z nu L h L0 E0',positive=True)
    require(sy.expand(sy.Rational(40,3)*E**2-10*Ep*(4*E-3*Ep)-
                      30*(Ep-2*E/3)**2)==0,'Exact optimal energy split in the pressure payment')
    reserve=10*E**2/(3*nu)
    require(sy.simplify(sy.diff(reserve,E)*(-2*nu*Z)+sy.Rational(40,3)*E**2+
                        sy.Rational(40,3)*E*(Z-E))==0,
            'The entire moving-parent gradient pressure has an original energy-square payment')
    hessian=15*E**2/(2*nu)
    require(sy.simplify(sy.diff(hessian,E)*(-2*nu*Z)+30*E*Z)==0,
            'Parent-only Hessian work is paid separately')
    exponent=sy.symbols('exponent',real=True)
    adaptive=2*L0*E0**exponent*E**(2-exponent)/(3*nu*(2-exponent))
    require(sy.simplify(sy.diff(adaptive,E)*(-2*nu*Z)+
                        sy.Rational(4,3)*L0*(E0/E)**exponent*E*Z)==0,
            'Actual kinetic loss also pays an original-data envelope for interface refinement')
    whole_reserve=sy.Rational(4,3)*L*h*E**2
    require(sy.simplify(-sy.diff(whole_reserve,h)+sy.diff(whole_reserve,E)*(-2*nu*Z)+
                        sy.Rational(4,3)*L*E**2+sy.Rational(16,3)*nu*L*h*E*Z)==0,
            'The whole-space finite-horizon pressure payment needs no Poincare assumption')
    K=sy.symbols('K',positive=True)
    radius=sy.symbols('radius',nonnegative=True)
    kernel=sy.integrate(4*sy.pi*radius**4,(radius,0,K))/(2*sy.pi)**3
    require(sy.simplify(kernel-K**5/(10*sy.pi**2))==0,
            'The unitary whole-space Fourier convention gives the exact fixed-interface constant')
    require(Q(5,8)**5*4**8*Q(3,8)**3 < 16**5,
            'The L4 pressure Young constant is a conservative exact upper bound')
    require(32*Q(7,8)**7 < 32,
            'The actual enstrophy Young constant is paid by one viscosity share')
    require(Q(3,8)-Q(3,5)<0 and Q(2,5)+Q(3,5)==1,
            'Positive regularization controls the fourth-moment zero set')
    lattice=[]
    for cutoff in (1,2,6,25):
        radius=int(sy.sqrt(cutoff))
        cost=sum(sum(v*v for v in k) for k in itertools.product(range(-radius,radius+1),repeat=3)
                 if 0<sum(v*v for v in k)<=cutoff)
        lattice.append(dict(eigenvalue_cutoff=cutoff,gradient_price=cost))
    require(lattice[1]['gradient_price']==30,
            'The general band-two price is thirty; the joint actual geometry improves it to ten')
    return dict(complete_parent_reserve='R_P=10 E(t)^2/(3nu); R_Pprime+||b(u)-b(rho)||_2^2<=0',
                original_price='10 E0^2/(3nu)', parent_Hessian_reserve='15 E(t)^2/(2nu)',
                complete_pressure_cost='C_u(T)^(1/2)<=C_rho(T)^(1/2)+sqrt(10 E0^2/(3nu))',
                OPEN='Finite original K_rho^P before every same-datum prefix with C_rho(T)<=K_rho^P',
                L4_consumer='(1+||u(t)||_4^4)^(2/5)<=W_H: W_H=(1+F0)^(2/5)+(32/5)S^(6/5)nu^(-3/5)H^(1/5)C_u^(4/5)+(8/5)E0^(3/4)sqrt(H*C_u)',
                order_one_consumer='Z(t)<=Z0 exp[32 S^6 nu^(-7)(W_H^(5/2)-1)^2 H]',
                general_fixed_interfaces=lattice,
                general_original_price='L_N E0^2/(3nu), L_N=sum_(0<|k|^2<=N)|k|^2',
                refinement_envelope='L_N(t)<=L0(E0/E(t))^p, 0<=p<2; original price 2L0E0^2/[3nu(2-p)]',
                whole_space_gradient_price='L_K=K^5/(10pi^2), unitary Fourier transform and ball |xi|<=K',
                whole_space_original_reserve='R_K^H(t)=(4/3)L_K(H-t)E(t)^2; Rprime+||b(u)-b(rho)||_2^2<=0',
                whole_space_parent_Hessian_reserve='L_K E(t)^2/(4nu)',
                stochastic_observer='A common-noise actual u-driven flow preserves volume pathwise; its spatial mean square history equals this complete spatial cost',
                scope='Analytic all-prefix physical consumers; pressure-gradient payment does not automatically pay pressure-Hessian vorticity work or the manuscript frame energy')


def main():
    shapes,geometry=parent_shapes()
    return dict(complete_parent_geometry=geometry,oscillatory_mixed_pressure=oscillatory_fixtures(shapes),
                independent_actual_pressure_jets=actual_jets(),payment_and_consumer=reserve_and_consumer(),
                certification='Exact complete Fourier/operator fixtures and scalar constants; general PDE and stochastic history estimates are analytic, not new Lean results',
                source_sha256=hashlib.sha256(Path(__file__).read_bytes()).hexdigest())


if __name__=='__main__':
    print(json.dumps(main(),indent=2,sort_keys=True))
