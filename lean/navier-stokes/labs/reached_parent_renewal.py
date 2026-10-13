#!/usr/bin/env python3
"""Reached parent renewal retains a finite observation-weight payment.

Complete original NS coefficients show a later sign reversal after the
first parent cancellation. The infinite heat tail starts at eighth order,
and a decreasing weight pays the first reached return while retaining full
diffusion. These positive-time and heat-tail arguments are analytic;
complete original-history payment and new Lean PDE certification are open.
"""
import argparse
import json
import math
from pathlib import Path

import sympy as sym
from sympy.polys.rings import PolyElement
import thermal_joint_memory as incoming

m, f, rc = incoming.m, incoming.f, incoming.rc
Q, add, scale, require = incoming.Q, incoming.add, incoming.scale, incoming.require
ROOT = Path(__file__).resolve().parent
INPUT_PIN = '635d713b4ba7649fa73c655e197292918536b2b875df512fb74482ef09d9e125'


def inputs():
    path = ROOT/'thermal_joint_memory_results.json'
    require(m.p.incoming.c.digest(path) == INPUT_PIN,
            'RPR1: the heat-adapted reserve retains its accepted receipt')
    row = json.loads(path.read_text())
    require(m.p.incoming.c.digest(ROOT/'thermal_joint_memory.py') == row['source_sha256'],
            'RPR1: the complete physical heat-tail source is unchanged')
    for name, pin in row['dependencies_sha256'].items():
        require(Path(name).name == name and m.p.incoming.c.digest(ROOT/name) == pin,
                'RPR1: every inherited physical source and receipt remains pinned')
    incoming.inputs()
    return row


def expr(value):
    return sym.factor(sym.sympify(m.p.show(value)))


def physical(field):
    require(not rc.divergence(field) and all(f.ORIGIN not in v for v in field),
            'RPR2: each complete coefficient is mean-zero and solenoidal')
    for component in field:
        for k, coefficient in component.items():
            if isinstance(coefficient, PolyElement):
                require(coefficient.ring.domain == f.QQ_I
                        and {str(v) for v in coefficient.ring.symbols} <= {'A','B','C','nu','q'},
                        'RPR2: all formal physical parameters are explicitly real')
                back = coefficient.ring.from_dict({monomial:f.QQ_I(c.x,-c.y)
                                                   for monomial,c in coefficient.items()})
            else:
                c = f.QQ_I.convert(coefficient)
                back = f.QQ_I(c.x,-c.y)
            require(component.get(tuple(-x for x in k),0) == back,
                    'RPR2: every reached coefficient retains Hermitian reality')


def coefficients(w, nu, order):
    out = [w]
    for n in range(order):
        source = add(*(rc.bilinear(out[i],out[n-i]) for i in range(n+1)))
        tangent = add(scale(nu,[f.lap(v) for v in out[n]]),source)
        out.append(scale(Q(1,n+1),tangent))
    for v in out:
        physical(v)
    return out


def norms(jets, order):
    return [f.add(*(m.dot(jets[i],jets[n-i]) for i in range(n+1)))
            for n in range(order+1)]


def moments(jets, order):
    norm = norms(jets,order)
    return [sum(m.pair(norm[i],norm[n-i]) for i in range(n+1))
            for n in range(order+1)]


def work(jets, tangents, order):
    norm = norms(jets,order)
    cross = [f.add(*(m.dot(jets[i],tangents[n-i]) for i in range(n+1)))
             for n in range(order+1)]
    return [4*sum(m.pair(norm[i],cross[n-i]) for i in range(n+1))
            for n in range(order+1)]


def tail_algebra():
    a,C,t,y,C1,C2 = sym.symbols('a C t y C1 C2',positive=True)
    R = C*t*t/a
    cost = sym.integrate((-a*t*t*y**3+C*t**4*y*y)/(2*y),(y,0,R))
    require(sym.factor(cost-C**3*t**8/(12*a*a)) == 0,
            'RPR4: the entire active heat tail has the exact eighth-order price')
    require(sym.factor(C1*t*R**3/6+C2*t**3*R**2/4
                       -t**7*(C1*C**3/(6*a**3)+C2*C*C/(4*a*a))) == 0,
            'RPR4: the complete active directional variation has seventh-order price')
    return dict(active_set='exp(-2tau)<=R=(C/a)t^2<1',
        positive_tail_price='C^3 t^8/(12a^2)',
        directional_tail_price='t^7[C1 C^3/(6a^3)+C2 C^2/(4a^2)]',
        analytic_premise='The mean-zero Fourier heat bound and actual smooth time remainder give g<=-a t^2 exp(-6tau)+C t^4 exp(-4tau).')


def reached_return():
    ring = f.QQ_I.poly_ring('A','B','C','nu')
    A,B,C,nu = ring.gens
    w = add(scale(A,m.p.base.old.original(1,0,0)),
            scale(B,m.p.base.old.original(0,1,0)),
            scale(C,m.p.base.old.original(0,0,1)))
    jets = coefficients(w,nu,4)
    even,odd = zip(*(m.split(v) for v in jets))
    F,Fe,Fo = moments(jets,4),moments(even,4),moments(odd,4)
    M = [F[i]-Fe[i]-Fo[i] for i in range(5)]
    N = [add(*(rc.bilinear(jets[i],jets[n-i]) for i in range(n+1))) for n in range(4)]
    Ne,No = zip(*(m.split(v) for v in N))
    P = work(jets[:4],N,3)
    Qs = [a+b for a,b in zip(work(even[:4],Ne,3),work(odd[:4],No,3))]
    symbols = {str(v):v for value in F+M+P+Qs for v in expr(value).free_symbols}
    a,b,c,v = (symbols[k] for k in ('A','B','C','nu'))
    X = 3*a*a+2*b*b+3*c*c
    kappa = 4*b*b/(3*X)
    Fc,Mc = [expr(x) for x in F],[expr(x) for x in M]
    gap = [sym.factor(Fc[n]+kappa*Mc[n]-Fc[0]*(-4*v)**n/sym.factorial(n))
           for n in range(5)]
    L = [sym.factor(expr(P[n])+kappa*(expr(P[n])-expr(Qs[n]))) for n in range(4)]
    polynomial = 375*a**4+527*a*a*b*b+4557*a*a*c*c+38*b**4-255*b*b*c*c-498*c**4
    a3 = -a*a*b*b*c*c*polynomial/(3240*X)
    require(gap[:3] == [0,0,0] and L[:3] == [0,0,0]
            and sym.factor(L[3]-a3) == 0,
            'RPR3: the first reached return retains all parameter and viscous cancellations')
    require(sym.factor(gap[3]+a*a*c*c*v*(a*a+2*b*b+3*c*c)/12) == 0
            and sym.factor(gap[4].subs(v,0)-a3/4) == 0,
            'RPR3: the complete original heat comparison retains the later quartic return')
    cy = m.p.incoming.c
    cx = cy.cosine_vector((1,0,0),(1,0,0))[0]
    sy,sz = rc.mode((0,1,0),Q(1),True),rc.mode((0,0,1),Q(1),True)
    literal = f.scale(-A*B*C/3,f.mul(cx,f.mul(sy,sz)))
    f.equal(jets[2][1],literal,'RPR3: pressure creates the complete new y velocity at second order')
    m2 = a*a*c*c*X/8
    require(sym.factor(Mc[2]-m2) == 0 and sym.factor(Mc[3]+6*v*m2) == 0,
            'RPR3: actual shared memory retains its full viscous evolution')
    heat_ring = f.QQ_I.poly_ring('A','B','C','nu','q')
    def heated(field):
        return [{k:heat_ring.ring.from_dict({monomial+(sum(x*x for x in k),):coefficient
                                           for monomial,coefficient in poly.items()})
                 for k,poly in component.items()} for component in field]
    hj = [heated(j) for j in jets[:4]]
    for field in hj:
        physical(field)
    he,ho = zip(*(m.split(j) for j in hj))
    hF,hFe,hFo = moments(hj,3),moments(he,3),moments(ho,3)
    hM = [expr(hF[n]-hFe[n]-hFo[n]) for n in range(4)]
    q = next(x for x in hM[2].free_symbols if str(x)=='q')
    require(hM[:2] == [0,0] and sym.factor(hM[2]-m2*q**6) == 0
            and sym.factor(hM[3]+6*v*m2*q**6) == 0,
            'RPR4: the complete heat-clock expansion keeps the infinite-tail leading terms')
    fixture = {a:1,b:1,c:3}
    require(sym.factor(kappa.subs(fixture)) == sym.Rational(1,24)
            and sym.factor(a3.subs(fixture)) == sym.Rational(17,288)
            and sym.factor(gap[4].subs(v,0).subs(fixture)) == sym.Rational(17,1152)
            and Fc[0].subs(fixture) == sym.Rational(333,8),
            'RPR5: the original positive-return fixture retains its exact initial capital')
    initial = m.p.base.old.original(1,1,3)
    mu = Q(1,5000)
    projected = coefficients(initial,mu,4)
    canonical,_ = m.heat.se.sp.cy.velocity_time_jets(initial,mu,4)
    for n,(left,right) in enumerate(zip(projected,canonical)):
        rc.equal_vectors(scale(math.factorial(n),left),right,
                         ('RPR5: independent canonical-pressure NS derivative',n))
    rho = a*a*b*b*c*c*(a*a+b*b+c*c)/12960
    chi_positive,chi_negative = (a3+rho)/(4*m2),rho/(4*m2)
    require(sym.factor(a3-4*chi_positive*m2+rho) == 0
            and sym.factor(a3-4*chi_negative*m2-(a3-rho)) == 0,
            'RPR6: both signed branches retain the complete cost of changing weight')
    require(sym.factor(chi_positive.subs(fixture)) == sym.Rational(1,2160)
            and rho.subs(fixture) == sym.Rational(11,1440),
            'RPR6: finite original weight pays the first actually reached positive return')
    lam = sym.symbols('lambda',positive=True)
    require(sym.factor(kappa.subs({a:lam*a,b:lam*b,c:lam*c})-kappa) == 0
            and sym.factor(a3.subs({a:lam*a,b:lam*b,c:lam*c})-lam**8*a3) == 0
            and sym.factor(chi_positive.subs({a:lam*a,b:lam*b,c:lam*c})-lam**2*chi_positive) == 0,
            'RPR6: amplitude scaling carries the same finite weight and its spent amount')
    return dict(original_fourth_moment=str(Fc[0]),original_weight=str(kappa),
        memory_time_coefficients=[str(x) for x in Mc],
        original_heat_gap_coefficients=[str(x) for x in gap],
        complete_nonlinear_bill_coefficients=[str(x) for x in L],
        reached_y_velocity='-(ABC/3)cos(x)sin(y)sin(z)t^2+O(t^3)',
        heat_memory_coefficients=[str(x) for x in hM],
        infinite_tail_analytic='K(u(t))=O(t^8), A_K(u(t),N(u(t)))=O(t^7); active heat times satisfy exp(-2tau)<=C t^2.',
        positive_return_fixture=dict(amplitudes=[1,1,3],kappa='1/24',initial_F='333/8',
            nonlinear_t3='17/288',inviscid_parameter_gap_t4='17/1152'),
        actual_positive_viscosity_analytic='For every fixed nu>0, sufficiently large lambda gives an actual same-original-family gain >=c lambda^4 at time tau0/lambda, with integrated D<=C nu lambda^3. One finite burst; original F also scales as lambda^4.',
        original_weight_payment=dict(rho=str(rho),chi='([a]_++rho)/(4m2)',
            positive_branch=str(sym.factor(chi_positive)),negative_branch=str(sym.factor(chi_negative)),
            schedule='kappa(t)=kappa0-chi t^2; keep kappa>=kappa0/2 on the original local interval',
            complete_balance='Dplus J+D_kappa=L_kappa+kappa_prime(M+K); full diffusion retained',
            complete_t3='a-[a]_+-rho<=-rho',fixture_chi='1/2160',fixture_paid_t3='-11/1440'),
        analytic_scope='Local smooth PDE transfer, uniform positive-viscosity interval, infinite heat-tail bounds, actual finite burst and local carried payment are analytic. No surface closure, later-time reset, indefinite renewal or unforced singularity is claimed.')


def odd_sector():
    w = m.heat.se.sp.cy.seed(1)
    z = rc.bilinear(w,w)
    rows = []
    for phase in (-1,1):
        u = add(w,scale(Q(phase),z))
        physical(u)
        e,o = m.split(u)
        N = rc.bilinear(u,u)
        require(not any(e) and not any(m.split(N)[0]),
                'RPR7: the physical odd sector retains its complete nonlinear source')
        P = m.derivative(u,N)
        D = -m.derivative(u,[f.lap(v) for v in u])
        F = m.fourth(u)
        nu = Q(1,5000)
        actual = m.p.base.old.rhs(u,nu)
        require(expr(P) == -phase and expr(D) == sym.Rational(267,8)
                and expr(F) == sym.Rational(399,64),
                'RPR7: equal odd resources retain opposite full physical pressure work')
        require(not any(m.split(actual)[0]) and expr(m.derivative(u,actual)) == -phase-sym.Rational(267,40000),
                'RPR7: positive viscosity retains the exact physical odd growth tangent')
        energy = m.dot(u,u).get(f.ORIGIN,f.ZERO)
        require(expr(energy) == sym.Rational(9,4) and not m.joint_memory(e,o),
                'RPR7: finite original energy does not supply a missing parity-memory observation')
        rows.append(dict(phase=phase,energy=str(expr(energy)),F=str(expr(F)),
                         pressure=str(expr(P)),D1=str(expr(D)),
                         actual_F_rate=str(expr(m.derivative(u,actual)))))
    return dict(original_parent='w=(sin y,sin z,sin x), z=B(w,w), u=w+phase*z',
        physical_fixtures=rows,nu='1/5000',
        invariance_analytic='I B(u,u)=-B(Iu,Iu); odd u has odd complete NS tangent. Physical inversion symmetry and uniqueness preserve the odd sector on every actual smooth prefix.',
        blind_observation='e=0, M=K=0, J_kappa=F for every nonnegative time-varying weight; switching work also vanishes.',
        positive_fixture_rate='39733/40000 at phase=-1',
        scope='Specified actual odd initial data. They are not claimed later reached states of the original cosine family. Moving the inversion centre changes the observation and requires its own priced defects. Complete original history remains open.')


def main(args):
    row = inputs()
    result = reached_return()
    tail = tail_algebra()
    odd = odd_sector()
    dependencies = dict(row['dependencies_sha256'])
    for name in ('thermal_joint_memory.py','thermal_joint_memory_results.json'):
        dependencies[name] = m.p.incoming.c.digest(ROOT/name)
    receipt = dict(source_sha256=m.p.incoming.c.digest(Path(__file__)),
        input_receipt_sha256=INPUT_PIN,dependencies_sha256=dependencies,reached_return=result,
        infinite_tail_algebra=tail,
        invariant_odd_sector=odd,
        first_reached_return_paid_locally_analytic=True,complete_independent_family_paid=False,
        complete_original_nonlinear_history_paid=False,arbitrary_data_paid=False,new_Lean_PDE_certificate=False)
    payload = json.dumps(receipt,indent=2)+'\n'
    target = ROOT/'reached_parent_renewal_results.json'
    if args.write:
        target.write_text(payload)
    else:
        require(target.read_text() == payload,'RPR8: fresh exact replay retains every source and receipt byte')
    print(json.dumps(dict(dependency_pins=len(dependencies),reached_sign_reversal=True,
        complete_infinite_heat_tail_analytic=True,finite_original_weight_payment_local_analytic=True,
        odd_invariant_observation_can_miss_physical_growth=True,
        complete_history_paid=False,new_Lean_PDE_certificate=False),indent=2),flush=True)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--write',action='store_true')
    main(parser.parse_args())
