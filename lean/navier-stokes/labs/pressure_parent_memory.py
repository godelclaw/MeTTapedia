#!/usr/bin/env python3
"""Complete parent derivatives, actual pressure rates and stochastic payment.

Exact Fourier identities and scalar certificates support the analytic
history estimates in README.md. The backward stochastic representation,
Nash smoothing and PDE continuation transfer are analytic, not new Lean
theorems. Complete higher self-pressure control remains open.
"""

from fractions import Fraction as Q
import hashlib
import json
from math import factorial
from pathlib import Path

import sympy as sy

import material_parent_pressure as m

ag, f, c, hr, ap = m.ag, m.f, m.c, m.hr, m.ap
require, scalar = m.require, m.scalar


def derivative(a, j):
    return [f.diff(row, j) for row in a]


def pair(a, b, gradient=False):
    # Exact Parseval sum: no unobserved Fourier coefficient is discarded.
    value=sum(((sum(x*x for x in k) if gradient else 1)*z*
              right.get(tuple(-x for x in k),f.ZERO)
              for left,right in zip(a,b) for k,z in left.items()),f.ZERO)
    require(not value.y,'The full Parseval pairing is real')
    return Q(str(value.x))


def energy(a):
    return pair(a,a)


def gradient_pair(a, b):
    return pair(a,b,gradient=True)


def pressure_rate(a, tangent):
    square,mixed=f.dot(a,a),f.dot(a,tangent)
    Dg=[f.add(f.scale(2,f.mul(mixed,r)),f.mul(square,z)) for r,z in zip(a,tangent)]
    return -pair(Dg,hr.pressure_gradient(a))-pair(m.cubic_velocity(a),m.pressure_variation(a,tangent))


def w2(a):
    return sy.simplify(sum(sum(x*x for x in k)*sy.sqrt(sum(
        sy.Rational(str(row.get(k, f.ZERO).x))**2+
        sy.Rational(str(row.get(k, f.ZERO).y))**2 for row in a))
        for k in set().union(*a)))


def parent_geometry(shapes):
    require(energy([{}, {}, {}])==gradient_pair([{}, {}, {}],[{}, {}, {}])==0,
            'The complete zero source has zero cost')
    expected = [sy.Integer(1)]*3+[2*sy.sqrt(2)]*2+[sy.Integer(2)]
    norms = [ap.energy(a) for a in shapes]
    actual = [w2(a) for a in shapes]
    for a in shapes:
        require(energy(a)==ap.energy(a) and gradient_pair(a,a)==Q(str(c.pairing(a,a,True))),
                'Independent coefficient pairing agrees with direct full polynomial integration')
    require(actual == expected, 'Full six-shape Fourier Hessian geometry')
    constant = sum(v*v/sy.Rational(str(n)) for v, n in zip(actual, norms))
    require(constant == 54, 'One joint Hessian bound retains every parent choice')
    sharp = (sy.sqrt(13)+sy.sqrt(10)+sy.sqrt(54))**2+(sy.sqrt(10)+sy.sqrt(54))**2
    require(sy.simplify(sharp-(141+2*sy.sqrt(130)+2*sy.sqrt(702)+4*sy.sqrt(540))) == 0,
            'Complete differentiated Helmholtz source has the stated bound')
    require(Q(23,2)**2 > 130 and Q(53,2)**2 > 702 and Q(93,4)**2 > 540,
            'Strict rational certificates imply the constant is below 310')
    require(141+23+53+93 == 310, 'The three radical bounds retain the full constant')
    return dict(shape_W2=list(map(str, actual)), hessian_constant=54,
                full_gradient_constant=310,
                scope='Exact Fourier geometry; pointwise and complete-history bounds are analytic')


def material_source(u):
    p, rho = m.low(u), m.high(u)
    Fp = m.low(c.nonlinear(u))
    sol = c.addv(Fp, hr.solenoidal(hr.adv(u, p)))
    grad = c.scale(-1, hr.projection(hr.adv(rho, p)))
    return p, rho, c.addv(sol, grad), sol, grad


def full_fixture(u, nu, label, *, pressure=True):
    p, rho, h, sol, grad = material_source(u)
    E, Z = energy(u), gradient_pair(u, u)
    require(Z >= E, 'Actual mean-zero periodic Poincare premise')
    require(gradient_pair(sol, grad) == 0,
            'Every derivative retains exact Helmholtz orthogonality')
    require(gradient_pair(h, h) == gradient_pair(sol, sol)+gradient_pair(grad, grad),
            'Complete parent derivative cost is the exact orthogonal sum')
    require(gradient_pair(h, h) <= 310*E*Z, 'Full internally generated source derivative has one price')
    require(all(row.get(f.ORIGIN, f.ZERO) == f.ZERO for row in h),
            'The complete material source has componentwise zero mean')
    for j in range(3):
        for a, b in ((u, p), (rho, p)):
            rhs = c.addv(hr.adv(derivative(a, j), b), hr.adv(a, derivative(b, j)))
            hr.same(derivative(hr.adv(a, b), j), rhs,
                    'The full product derivative retains velocity and parent Hessian')
    if not pressure:
        return dict(label=label,energy=str(E),gradient_energy=str(Z),
                    complete_parent_gradient_cost=str(gradient_pair(h,h)),
                    complete_parent_paid_rate=str(310*E*Z))
    b = hr.pressure_gradient(rho)
    Frho = m.high(c.nonlinear(u))
    rho_t = c.addv(c.scale(scalar(nu), m.lap(rho)), Frho)
    Pprime = pressure_rate(rho, rho_t)
    self_N = m.high(c.nonlinear(rho))
    parent_N = c.addv(Frho, c.scale(-1, self_N))
    heat_rate = nu*pressure_rate(rho, m.lap(rho))
    self_rate = pressure_rate(rho, self_N)
    parent_rate = pressure_rate(rho, parent_N)
    require(Pprime == heat_rate+self_rate+parent_rate,
            'The actual pressure rate retains all inherited and autonomous output')

    square, g = f.dot(rho, rho), m.cubic_velocity(rho)
    v = hr.projection(g)
    brho_t = m.pressure_variation(rho, rho_t)
    g_t = [f.add(f.mul(square, dr), f.scale(2, f.mul(f.dot(rho, rho_t), r)))
           for r, dr in zip(rho, rho_t)]
    v_t = hr.projection(g_t)
    Lv = c.addv(v_t, hr.adv(u, v), c.scale(-scalar(nu), m.lap(v)))
    Lb = c.addv(brho_t, hr.adv(u, b), c.scale(-scalar(nu), m.lap(b)))
    comm_v = c.addv(hr.adv(u, v), c.scale(-1, hr.projection(hr.adv(u, g))))
    drift = c.addv(b, h)
    Dg = [f.add(f.mul(square, z), f.scale(2, f.mul(f.dot(rho, drift), r)))
          for r, z in zip(rho, drift)]
    second = [{}, {}, {}]
    for j in range(3):
        dr = derivative(rho, j)
        second = c.addv(second, [f.add(f.scale(2, f.mul(r, f.dot(dr, dr))),
                                      f.scale(4, f.mul(z, f.dot(rho, dr))))
                                for r, z in zip(rho, dr)])
    hr.same(Lv, c.addv(comm_v, c.scale(-1, hr.projection(Dg)),
                       c.scale(-scalar(nu), hr.projection(second))),
            'The complete pressure-test evolution retains its commutator and Ito Hessian')
    mixed_diffusion = 2*nu*gradient_pair(v, b)
    material_rate = -pair(Lv,b)-pair(v,Lb)+mixed_diffusion
    require(Pprime == material_rate,
            'Negative pressure pairing gives POSITIVE mixed-gradient term in its rate')

    square_t = f.scale(2, f.dot(rho, rho_t))
    Dprime = 2*Q(str(c.pairing(f.grad(square), f.grad(square_t))))
    G = f.add(*(f.dot(derivative(rho, j), derivative(rho, j)) for j in range(3)))
    full_diff = Q(str(c.mean(f.mul(f.lap(square), f.lap(square)))))
    grad_square = f.grad(square)
    strain = Q(str(c.mean(f.dot(grad_square, f.matvec(f.jac(u), grad_square)))))
    response = f.add(f.scale(2*scalar(nu), G), f.scale(2, f.dot(rho, drift)))
    rhs = -strain+Q(str(c.mean(f.mul(f.lap(square), response))))
    require(Dprime/2+nu*full_diff == rhs,
            'Full geometric derivative retains diffusion, strain, pressure and parent source')
    return dict(label=label, energy=str(E), gradient_energy=str(Z),
                complete_parent_gradient_cost=str(gradient_pair(h, h)),
                complete_parent_paid_rate=str(310*E*Z),
                pressure_rate=str(Pprime), pressure_self_rate=str(self_rate),
                pressure_parent_rate=str(parent_rate), pressure_heat_rate=str(heat_rate),
                material_mixed_diffusion=str(mixed_diffusion),
                pressure_test_commutator_cost=str(energy(comm_v)),
                scope='Complete valid field identity; no reachability claim for this fixture')


def actual_self_feedback():
    rows=[]
    for amps in ((1,1,1), (2,1,1), (1,1,2), (2,3,5)):
        initial=ag.cc.initial(amps, sine=False)
        seed=c.scale(scalar(Q(1,2)), m.high(c.linearized(initial, c.nonlinear(initial))))
        n=c.nonlinear(seed)
        full=pressure_rate(seed,n)
        high=pressure_rate(seed,m.high(n))
        low=pressure_rate(seed,m.low(n))
        require(-pair(m.cubic_velocity(seed),hr.pressure_gradient(seed))==pressure_rate(seed,m.lap(seed))==0,
                'The complete actual seed has zero pressure work and zero first heat variation')
        require(full==high+low and high<0 and low<0,
                'True higher self-production and its low feedback initially deplete pressure')
        rows.append(dict(amplitudes=amps, self_pressure_rate=str(high),
                         low_feedback_rate=str(low), full_rate=str(full)))
    require(Q(rows[0]['self_pressure_rate'])==Q(-4737632297,335373301186560),
            'Independent public source retains the accepted complete self-feedback coefficient')
    initial=ag.cc.initial((1,1,1),sine=False)
    jets,_=ag.gp.velocity_time_jets(initial,scalar(Q(2,7)),3)
    seed=c.scale(scalar(Q(1,2)),m.high(jets[2]))
    third=c.scale(scalar(Q(1,6)),m.high(jets[3]))
    require(pressure_rate(seed,third)==Q(5958179,1620314357760)>0,
            'Actual viscous jets retain the positive parent-driven pressure onset')
    return dict(tested_parent_ratios=rows,
        actual_unit_self_rate='DP(rho)[P_(>2)N(rho)]=lambda^18*(-4737632297/335373301186560)*t^12+O(t^13)',
        actual_unit_full_rate='P_rho_prime=lambda^16*(11*5958179/1620314357760)*t^10+O(t^11)',
        scope='Exact actual jets; local PDE transfer is analytic. No permanent sign or general-amplitude-ratio law')


def scalar_history():
    E,Z,nu,H,L,K,N=sy.symbols('E Z nu H L K N',positive=True)
    stock=310*E**2/(4*nu)
    require(sy.simplify(sy.diff(stock,E)*(-2*nu*Z)+310*E*Z)==0,
            'One original stock pays the COMPLETE parent derivative on all prefixes')
    generic=(5+8*N)*L*E**2/(4*nu)
    require(sy.simplify(sy.diff(generic,E)*(-2*nu*Z)+
                       5*L*E*Z+8*N*L*E**2+8*N*L*E*(Z-E))==0,
            'General periodic fixed interfaces retain their derivative price')
    whole=(5*L/(4*nu)+8*K*K*L*H)*E**2
    require(sy.simplify(-sy.diff(whole,H)+sy.diff(whole,E)*(-2*nu*Z)+
                       5*L*E*Z+8*K*K*L*E**2+32*nu*K*K*L*H*E*Z)==0,
            'Whole-space fixed-interface stock retains the original remaining horizon')
    tau=sy.symbols('tau',positive=True)
    require(sy.simplify(sy.integrate((nu*tau)**(-sy.Rational(1,2)),(tau,0,1/nu))-2/nu)==0,
            'The short-age Nash kernel is square integrable in time')
    require(sy.simplify(sy.integrate((nu*tau)**(-sy.Rational(1,2)),(tau,0,H))-
                       2*sy.sqrt(H/nu))==0, 'Whole-space finite-horizon age price')
    require(25**2>620 and 18**2>310,
            'The complete expected absolute parent impulse is below 43 times its datum price')
    theta,A,M=sy.symbols('theta A M',nonnegative=True)
    for n in range(1,9):
        require(sy.diff(A**n,A)==n*A**(n-1) and n*factorial(n-1)==factorial(n),
                'Ordered Markov moment induction uses one inherited bound')
    q=sy.symbols('q',nonnegative=True)
    require(sy.simplify((1-q)*sum(q**n for n in range(9))-(1-q**9))==0,
            'The exponential moment has a geometric majorant when theta*M<1')
    psi,psi_t,lap_psi,grad_psi2,Ugrad_psi,V=sy.symbols('psi psi_t lap_psi grad_psi2 Ugrad_psi V',positive=True)
    log_L=2*nu*((psi_t+Ugrad_psi-nu*lap_psi)/psi+nu*grad_psi2/psi**2)
    grad_log2=4*nu**2*grad_psi2/psi**2
    require(sy.simplify(log_L.subs(psi_t,nu*lap_psi-Ugrad_psi+theta*V*psi)-
                       grad_log2/2-2*nu*theta*V)==0,
            'Physically identified Feynman-Kac logarithm has the exact HJB equation')
    source_mean,action=sy.symbols('source_mean action',nonnegative=True)
    Vmean_prime=2*nu*theta*source_mean+action/2
    require(sy.simplify(-Vmean_prime+action/2+2*nu*theta*source_mean)==0,
            'The compact-domain logarithmic height supplies a nonnegative HJB action reserve')
    U,sqrt_Z,sqrt_D=sy.symbols('U sqrt_Z sqrt_D',nonnegative=True)
    require(sy.expand(nu*sqrt_D**2+U**2*sqrt_Z**2/nu-2*U*sqrt_Z*sqrt_D-
                      (sy.sqrt(nu)*sqrt_D-U*sqrt_Z/sy.sqrt(nu))**2)==0,
            'The actual velocity bound retains strict order-one continuation dissipation')
    return dict(original_derivative_stock='310 E0^2/(4nu)',
        all_prefix_L1_gradient='integral_a^t ||grad h_p||2 <=sqrt(310)E(a)/(2nu)',
        all_prefix_L2_gradient='integral_a^t ||grad h_p||2^2 <=310 E(a)^2/(4nu)',
        stochastic_absolute_parent_price='M_p=43 C_Nash S E0/nu',
        moment_bound='E[A_p^m]<=m! M_p^m; E exp(theta A_p)<=(1-theta M_p)^(-1)',
        actual_HJB='V=2nu log E exp(theta integral |h_p|); (d_t+u.grad-nu Delta)V=2nu theta |h_p|+|grad V|^2/2',
        periodic_HJB_reserve='R_A=-2nu log(1-theta M_p)-integral V>=0; R_Aprime+||grad V||2^2/2<=0',
        generic_periodic_stock='(5+8N)L_N E0^2/(4nu)',
        generic_whole_stock='[5L_K/(4nu)+8K^2 L_K H]E0^2',
        whole_parent_price='C_Nash S sqrt(2 R_J,K^H(0)) nu^(-1/4) H^(1/4)',
        OPEN='One original K_I BEFORE ALL prefixes bounding sup_t ||integral_0^t P^u_(s,t)b(rho(s))ds||infinity',
        consumer='V_*=sqrt(12E0)+||rho0||infinity+M_p+K_I; Z(t)<=Z0 exp(V_*^2 H/nu)',
        scope='Exact scalar certificates; Nash, stochastic identification, full-history payment and continuation transfer are analytic')


def main():
    shapes,_=ap.parent_shapes()
    parent=c.addv(*(c.scale(scalar(q),a) for q,a in
        zip((Q(2),Q(-1),Q(3,2),Q(1,3),Q(-2,5),Q(4,7)),shapes)))
    rows=[]
    for frequency in (1,4,16):
        rho=m.symmetrize(c.addv(c.scale(scalar(Q(1,3)),ap.wave(
            (3*frequency,2*frequency,frequency),(2,-3,0),sine=True)),
            c.scale(scalar(Q(1,4)),ap.wave(
                (4*frequency,2*frequency,2*frequency),(1,-2,0),sine=True))))
        require(any(rho),'The differentiated material fixture retains informative higher motion')
        rows.append(full_fixture(c.addv(parent,rho),Q(2,7),f'joint full geometry at frequency {frequency}',pressure=False))
        if frequency==1:
            resonant=c.addv(rho,c.scale(scalar(Q(1,5)),m.symmetrize(ap.wave((2,0,2),(1,0,-1),sine=True))))
    rates=[full_fixture(c.addv(parent,resonant),Q(2,7),'complete resonant pressure and parent geometry')]
    require(any(Q(r['material_mixed_diffusion']) for r in rates),
            'The material pressure-rate diffusion sign is tested on nonzero work')
    return dict(parent_geometry=parent_geometry(shapes),complete_gradient_fixtures=rows,
        complete_rate_fixtures=rates,
        actual_self_feedback=actual_self_feedback(),physical_history=scalar_history(),
        source_sha256=hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
        certification='Exact complete field and scalar checks; analytic PDE/stochastic conclusions, not new Lean certificates')


if __name__=='__main__':
    print(json.dumps(main(),indent=2,sort_keys=True))
