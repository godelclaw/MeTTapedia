#!/usr/bin/env python3
"""Convex joint receivers, complete NS sources and an actual-history test.

The joint quartic keeps shared phases and favorable scalar diffusion.
Complete Fourier coefficients support an analytic first-window payment.
An optional consumer transfers a later stock increase through the existing
whole-velocity enclosure. Neither PDE argument is newly Lean-certified.
"""
import argparse
from fractions import Fraction as Q
import hashlib
import json
import math
from pathlib import Path
import sys

import sympy as s
import weighted_component_return as w

f, c, pm, m, sc, require = w.f, w.c, w.j.pm, w.m, w.sc, w.require
A, B, C = w.A, w.B, w.C


def fourth_coefficients(fields):
    order = len(fields)-1
    square = [f.add(*(f.mul(fields[i], fields[n-i]) for i in range(n+1)))
              for n in range(order+1)]
    return [s.factor(sum(w.mean_product(square[i], square[n-i])
                         for i in range(n+1))) for n in range(order+1)]


def family_coefficients():
    jets = w.coefficient_jets(4)
    plus = [f.add(u[0], u[2]) for u in jets]
    minus = [f.add(u[0], f.scale(-1, u[2])) for u in jets]
    fp, fm = fourth_coefficients(plus), fourth_coefficients(minus)
    original = s.Rational(3, 8)*(A**4+4*A*A*B*B+4*A*A*C*C+B**4
                                +4*B*B*C*C+C**4)
    expected = [original, 0, -A*A*B*B*C*C/2, 0,
                A*A*B*B*C*C*(490*A*A-74*B*B-59*C*C)/4320]
    for actual, other, target in zip(fp, fm, expected):
        w.zero(actual-target, 'CJR2: complete original-family joint receiver coefficient')
        w.zero(actual-other, 'CJR2: both receiver orientations retain the same full integral')
    horizontal, vertical, q2, moments = w.component_moments(jets)
    sources = w.full_pressure_sources(jets, horizontal, vertical, q2, moments)
    pressure = [f.tensor_pressure([[f.add(*(f.mul(jets[i][row], jets[n-i][col])
                                           for i in range(n+1)))
                                   for col in range(3)] for row in range(3)])
                for n in range(4)]
    joint_work = []
    for fields, sign in ((plus, 1), (minus, -1)):
        squares = [f.add(*(f.mul(fields[i], fields[n-i]) for i in range(n+1))) for n in range(4)]
        cubes = [f.add(*(f.mul(squares[i], fields[n-i]) for i in range(n+1))) for n in range(4)]
        gradients = [f.add(f.diff(pi, 0), f.scale(sign, f.diff(pi, 2))) for pi in pressure]
        work = [s.factor(-sum(w.mean_product(cubes[i], gradients[n-i]) for i in range(n+1)))
                for n in range(4)]
        for n, coefficient in enumerate(work):
            w.zero(coefficient-(n+1)*expected[n+1]/4,
                   'CJR2: independent full canonical pressure work matches the entire receiver evolution')
        joint_work.append(work)

    # Independent full derivative-jet recurrence at several parent ratios.
    independent = []
    for amplitudes in ((1, 1, 1), (Q(1, 4), 1, 1), (3, 1, 1), (-1, 2, -3)):
        initial = w.j.fb.fp.ag.cc.initial(amplitudes, sine=False)
        derivatives, _ = c.velocity_time_jets(initial, sc(0), 4)
        replacements = dict(zip(w.RING.symbols, map(s.Rational, amplitudes)))
        for n, (polynomial, derivative) in enumerate(zip(jets, derivatives)):
            actual = [{k: f.QQ_I.from_sympy(w.RING.to_sympy(v).subs(replacements))
                       for k, v in row.items()} for row in polynomial]
            w.j.fb.hr.same(actual, c.scale(sc(Q(1, math.factorial(n))), derivative),
                           'CJR2: independent complete NS coefficient and derivative recurrences')
        independent.append(list(map(str, amplitudes)))

    alpha, beta = s.symbols('a beta', positive=True)
    zh0 = (A*A+B*B)/2
    fq0 = s.Rational(3, 8)*C**4
    r0 = s.factor(2*alpha*zh0**2+2*fq0+beta*original)
    f0 = (3*A**4+12*A*A*B*B+4*A*A*C*C+3*B**4+4*B*B*C*C+3*C**4)/8
    d0 = (A**4+B**4+C**4)/2+2*A*A*B*B
    w.zero(4*f0-d0-(A**4+B**4+C**4+4*A*A*B*B+2*A*A*C*C+2*B*B*C*C),
           'CJR4: original radial diffusion has a strictly positive quartic gap')
    full_square = f.dot(jets[0], jets[0])
    w.zero(w.mean_product(full_square, full_square)-f0, 'CJR4: literal whole-fluid original quartic')
    w.zero(w.pair(f.grad(full_square), f.grad(full_square))-d0,
           'CJR4: literal whole-fluid original radial diffusion')
    # The component stock's fourth coefficient is WCR3's full coefficient.
    zh = moments['Z_h']
    zhsquare = [s.factor(sum(zh[i]*zh[n-i] for i in range(n+1))) for n in range(5)]
    fq = fourth_coefficients([u[2] for u in jets])
    complete = [s.factor(2*alpha*zhsquare[n]+2*fq[n]+beta*fp[n]) for n in range(5)]
    r4 = s.factor(A*A*B*B*C*C*(52*alpha*(A*A+B*B)-6*C*C)/576+beta*expected[4])
    for n, target in enumerate([r0, 0, -beta*A*A*B*B*C*C/2, 0, r4]):
        w.zero(complete[n]-target, 'CJR2: the complete joint stock retains every horizontal feedback coefficient')
    return dict(F_mix_coefficients=list(map(str, expected)),
                R_joint_initial=str(r0), R_joint_second=str(-beta*A*A*B*B*C*C/2),
                R_joint_fourth=str(r4), F_initial=str(f0), D_initial=str(d0),
                original_gap=str(s.factor(4*f0-d0)),
                full_component_sources=sources, receiver_pressure_coefficients=[list(map(str, row)) for row in joint_work],
                independent_parent_ratios=independent,
                velocity_supports=[list(map(len, u)) for u in jets],
                scope='Complete Fourier coefficients; actual local PDE transfer is analytic')


def receiver(u, tangent, pressure, sign):
    field = f.add(u[0], f.scale(sign, u[2]))
    rate = f.add(tangent[0], f.scale(sign, tangent[2]))
    square = f.mul(field, field)
    cube = f.mul(square, field)
    F = w.j.fg.mean(f.mul(square, square))
    Fp = 4*w.j.fg.mean(f.mul(cube, rate))
    gradp = f.add(f.diff(pressure, 0), f.scale(sign, f.diff(pressure, 2)))
    P = -w.j.fg.mean(f.mul(cube, gradp))
    D = pm.energy(f.grad(square))
    return dict(F=F, rate=Fp, P=P, D=D)


def physical_fixture(amplitudes, viscosity, generated):
    u = w.j.fb.fp.ag.cc.initial(amplitudes, sine=False)
    if generated:
        u = c.addv(u, c.scale(sc(Q(1, 4)), c.nonlinear(u)))
    f.equal(f.trace(f.jac(u)), {}, 'CJR1: literal full solenoidal velocity')
    data = w.j.state(u)
    tangent = c.addv(data['N'], c.scale(sc(viscosity), m.lap(u)))
    pressure = f.tensor_pressure(f.tensor(u, u))
    rows = [receiver(u, tangent, pressure, sign) for sign in (1, -1)]
    for row in rows:
        require(row['rate'] == 4*row['P']-3*viscosity*row['D'],
                'CJR1: actual scalar receiver with full transport, pressure and viscosity')
        require(row['D'] >= 0, 'CJR1: each convex receiver has nonnegative diffusion')
    mix = {key: sum(row[key] for row in rows)/2 for key in rows[0]}
    p, q = u[0], u[2]
    direct = f.add(f.mul(f.mul(p, p), f.mul(p, p)),
                   f.mul(f.mul(q, q), f.mul(q, q)),
                   f.scale(6, f.mul(f.mul(p, p), f.mul(q, q))))
    require(mix['F'] == w.j.fg.mean(direct), 'CJR1: shared mixed fourth moment retained exactly')
    require(0 <= mix['F'] <= 2*data['F'], 'CJR1: joint moment is finite and controlled by the full quartic')
    horizontal = [u[0], u[1], {}]
    horizontal_rate = [tangent[0], tangent[1], {}]
    zh = pm.gradient_pair(horizontal, horizontal)
    zhp = 2*pm.gradient_pair(horizontal, horizontal_rate)
    lh = pm.energy(m.lap(horizontal))
    gh = pm.pair(c.scale(-1, m.lap(horizontal)),
                 [data['N'][0], data['N'][1], {}])
    fq = w.j.fg.mean(f.mul(f.mul(q, q), f.mul(q, q)))
    pq = -w.j.fg.mean(f.mul(f.mul(f.mul(q, q), q), f.diff(pressure, 2)))
    dq = pm.energy(f.grad(f.mul(q, q)))
    fqp = 4*w.j.fg.mean(f.mul(f.mul(f.mul(q, q), q), tangent[2]))
    require(zhp == 2*gh-2*viscosity*lh and fqp == 4*pq-3*viscosity*dq,
            'CJR3: complete existing component sources independently retained')
    alpha, beta = s.symbols('a beta', positive=True)
    stock = 2*alpha*s.Rational(str(zh))**2+2*s.Rational(str(fq))+beta*s.Rational(str(mix['F']))
    stock_rate = 4*alpha*s.Rational(str(zh))*s.Rational(str(zhp))+2*s.Rational(str(fqp))+beta*s.Rational(str(mix['rate']))
    source_rate = (8*alpha*s.Rational(str(zh))*s.Rational(str(gh))+8*s.Rational(str(pq))
                   +4*beta*s.Rational(str(mix['P']))-8*viscosity*alpha*s.Rational(str(zh))*s.Rational(str(lh))
                   -6*viscosity*s.Rational(str(dq))-3*viscosity*beta*s.Rational(str(mix['D'])))
    w.zero(stock_rate-source_rate, 'CJR3: complete joint reserve derivative')
    if not generated:
        w.zero(stock_rate+4*viscosity*stock, 'CJR4: actual original viscous reserve rate')
    return dict(amplitudes=list(map(str, amplitudes)), viscosity=str(viscosity),
                generated_parent_datum=generated, receivers=[{k: str(v) for k, v in row.items()} for row in rows],
                joint={k: str(v) for k, v in mix.items()},
                components={k: str(v) for k, v in dict(Z_h=zh, G_h=gh, P_q=pq, L_h=lh, D_q=dq).items()},
                stock=str(stock), full_stock_rate=str(s.factor(stock_rate)),
                scope='Exact full actual NS state derivatives; generated states are separately declared initial data')


def scalar_and_symmetry_checks():
    p, q, x, y = s.symbols('p q x y', real=True)
    joint = ((p+q)**4+(p-q)**4)/2
    w.zero(joint-(p**4+q**4+6*p*p*q*q), 'CJR1: convex receiver identity')
    w.zero(2*(p*p+q*q)**2-joint-(p*p-q*q)**2,
           'CJR1: division-free whole-quartic upper bound')
    hessian = s.hessian(joint, (p, q))
    positive = 6*((p+q)**2*(x+y)**2+(p-q)**2*(x-y)**2)
    w.zero((s.Matrix([x, y]).T*hessian*s.Matrix([x, y]))[0]-positive,
           'CJR1: joint convex diffusion retains shared gradient directions')
    require((s.Matrix([1, -1]).T*s.hessian(p*p*q*q, (p, q)).subs({p: 1, q: 1})
             *s.Matrix([1, -1]))[0] == -4,
            'CJR1: the isolated mixed monomial does not have a nonnegative Hessian')
    import coupled_parent_tail as cp
    transform = ((-1, 1, 1), (0, 1, 1))
    for u in w.coefficient_jets(4):
        require(cp.transform(u, *transform) == u,
                'CJR5: full receiver coefficients preserve the actual phase symmetry')
    # The inherited exact nonlinearity/isometry checks identify the physical symmetry.
    symmetry = cp.symmetry_checks()
    R, F, Rp, Fp, nu, D, G, P, theta, weight = s.symbols('R F Rp Fp nu D G P theta w')
    rate = s.Rational(2, 5)*(theta*Rp-weight*Fp+Rp)
    cost = weight*(s.Rational(8, 5)*P-s.Rational(4, 5)*nu*D-s.Rational(8, 5)*nu*G)
    w.zero((rate+cost).subs(Fp, 4*P-3*nu*D-4*nu*G)
           -s.Rational(2, 5)*((1+theta)*Rp+nu*weight*D),
           'CJR3: full signed history cost with complete direction diffusion')
    return dict(phase_symmetry=transform, inherited_symmetries=symmetry,
                mixed_hessian_failure='direction (1,-1) at p=q=1 gives -4',
                history_defect='(2/5)[(1+theta)R_jointprime+nu*w*D]',
                scope='Analytic uniqueness preserves the isometry throughout the actual history')


def endpoint_certificate(directory, velocity_path):
    """Reuse the complete archived PDE enclosure; no new evolution or truncation."""
    import numpy as np
    import pressure_prefix_certificate as pc
    from pressure_operator_enclosure import Ball, product, linear
    from pressure_polynomial_enclosure import signed_inner, sqrt_upper, rational_upper
    from pressure_gradient_certificate import root_lower
    import finer_pressure_cost_enclosure as ce
    velocity = json.loads(Path(velocity_path).read_text())
    pc.arithmetic_check()
    require(velocity['n'] == 64 and Q(velocity['h_exact']) == Q(1, 64)
            and Q(velocity['nu_exact']) == Q(.0002) and len(velocity['records']) == 45
            and Q(velocity['T_exact']) == Q(45, 64), 'CJR6: entire stated velocity enclosure')
    enc = ce.ParentEnclosure(64)
    nu, change = Q(1, 5000), abs(Q(1, 5000)-Q(.0002))
    lower_nu = float(pc.down(.0002))
    require(Q(lower_nu) <= nu, 'CJR6: exact positive physical viscosity')
    digest = hashlib.sha256(); previous = None; X = Y = 0.
    for index, nominal in enumerate(velocity['records']):
        raw = list(np.load(Path(directory)/('slab-'+str(index)+'.npz'))['raw'])
        fingerprint = hashlib.sha256(b''.join(v.tobytes() for v in raw)).hexdigest()
        require(nominal['index'] == index and Q(nominal['start_exact']) == Q(index, 64)
                and Q(nominal['end_exact']) == Q(index+1, 64)
                and fingerprint == nominal['reference_sha256'], 'CJR6: exact same clock and every full raw reference')
        require(previous is None or np.array_equal(previous, raw[0]), 'CJR6: every inherited full-velocity seam matches')
        for v in raw: digest.update(v.tobytes())
        if index == 0:
            original = np.zeros_like(raw[0])
            for k, j, value in [((0, 1, 0), 0, Q(3, 2)), ((0, 0, 1), 0, Q(1, 2)), ((1, 0, 0), 2, Q(1, 2))]:
                original[k+(j,)] = float(value)
                original[tuple(-i % 64 for i in k)+(j,)] = float(value)
            require(np.array_equal(raw[0], original), 'CJR6: exact original 3:1:1 datum')
        previous = raw[-1].copy()
        row = dict(nominal)
        row['epsilon0'] = pc.add(row['epsilon0'], rational_upper(change*Q(row['D'])))
        row['epsilon1'] = pc.add(row['epsilon1'], rational_upper(37*change*Q(row['D'])))
        control = pc.control_step(X, Y, row, 1/64, lower_nu)
        X, Y = control['X'], control['Y']
    require(digest.hexdigest() == velocity['curve_sha256'], 'CJR6: complete original archived history hash')
    center, radius = pc.reconstruct(previous, enc.K, enc.k2)
    require(np.all(center[np.any(abs(enc.K) > enc.band, axis=-1)] == 0),
            'CJR6: full reference support, no new mode discard')
    z = signed_inner(center[..., :2], center[..., :2], enc.k2[..., None])
    gradient_radius = Q(sqrt_upper(Q(3*enc.band**2)))*Q(radius)
    refz = (max(Q(0), Q(root_lower(max(Q(0), z[0])))-gradient_radius)**2,
            (Q(sqrt_upper(max(Q(0), z[1])))+gradient_radius)**2)
    physical = enc.physical(Ball(center, radius), True)

    def fourth(field):
        return ce.compact(enc.mean(product(product(field, field, 'transport'),
                                           product(field, field, 'transport'), 'transport')))

    p = Ball(physical.center[..., 0:1], physical.radius, True)
    q = Ball(physical.center[..., 2:3], physical.radius, True)
    fq = fourth(q)
    plus = fourth(linear([p, q], [Q(1), Q(1)]))
    minus = fourth(linear([p, q], [Q(1), Q(-1)]))
    require(fq[1] < 1 and plus[1] < 256 and minus[1] < 256,
            'CJR6: verified reference L4 caps, including complete quadrature errors')
    # Mean-zero Sobolev controls the actual difference, including hidden modes.
    # A receiver's coefficient norm sqrt(2) is bounded above by 2.
    def fourth_error(cap, delta):
        return 4*cap**3*delta+6*cap*cap*delta**2+4*cap*delta**3+delta**4

    dq = fourth_error(Q(1), 17*Q(Y))
    dm = fourth_error(Q(4), 34*Q(Y))
    actual_z_low = max(Q(0), Q(root_lower(refz[0]))-Q(Y))**2
    actual_z_high = (Q(sqrt_upper(refz[1]))+Q(Y))**2
    dzsquare = (actual_z_low**2-25, actual_z_high**2-25)
    dfq = (fq[0]-dq-Q(3, 8), fq[1]+dq-Q(3, 8))
    fmix = ce.scale(ce.plus(plus, minus), Q(1, 2))
    dfmix = (fmix[0]-dm-Q(477, 8), fmix[1]+dm-Q(477, 8))
    lower = 3*dzsquare[0]+2*dfq[0]+dfmix[0]
    require(dzsquare[0] > 0 and lower > Q(9, 10),
            'CJR6: actual joint stock increases by more than 9/10 for beta=1 and every a>=3/2')
    slope = 2*dzsquare[0]+dfmix[0]
    coupled_price_lower = Q(3, 2)*slope+2*dfq[0]
    require(dfmix[1] < 0 and slope > 0 and coupled_price_lower > Q(11, 25),
            'CJR6: every a>=3/2 and 0<beta<=a has actual stock increase greater than 11/25')
    return dict(status='Actual original-history joint reserve payment fails', datum=velocity['datum'],
                nu_exact=str(nu), T_exact='45/64', records=45,
                curve_sha256=digest.hexdigest(), endpoint_X=X, endpoint_Y=Y,
                reference_Z_h=list(map(str, ce.compact(refz))),
                reference_F_q=list(map(str, fq)), reference_F_mix=list(map(str, fmix)),
                actual_Z_h_squared_change=list(map(str, ce.compact(dzsquare))),
                actual_F_q_change=list(map(str, ce.compact(dfq))),
                actual_F_mix_change=list(map(str, ce.compact(dfmix))),
                actual_stock_change_lower=str(ce.compact((lower, lower))[0]),
                coupled_price_stock_change_lower=str(ce.compact((coupled_price_lower, coupled_price_lower))[0]),
                coupled_prices='every a>=3/2 and 0<beta<=a', coupled_payment_defect_lower='22/125',
                necessary_beta_lower_at_minimum_a=str(ce.compact(((3*dzsquare[0]+2*dfq[0])/(-dfmix[0]),
                                                                (3*dzsquare[0]+2*dfq[0])/(-dfmix[0])))[0]),
                payment_defect_lower='9/25', prices='beta=1, every a>=3/2',
                scope='Existing analytic/computational PDE enclosure; one actual prefix, no new Lean PDE proof; finite original allowance remains open')


def dependencies():
    base = Path(__file__).resolve().parent
    return dict(sorted((Path(path).name, hashlib.sha256(Path(path).read_bytes()).hexdigest())
                       for module in tuple(sys.modules.values())
                       if (path := getattr(module, '__file__', None))
                       and Path(path).resolve().parent == base and Path(path).suffix == '.py'))


def degenerate_checks():
    reports = []
    for amplitudes in ((0, 2, 3), (2, 3, 0)):
        u = w.j.fb.fp.ag.cc.initial(amplitudes, sine=False)
        w.j.fb.hr.same(c.nonlinear(u), [{}, {}, {}], 'CJR4: full degenerate datum is an Euler equilibrium')
        w.j.fb.hr.same(m.lap(u), c.scale(-1, u), 'CJR4: full heat history has a single Laplacian eigenvalue')
        reports.append(dict(amplitudes=list(map(str, amplitudes)), history='u(t)=exp(-nu*t)u0'))
    u = w.j.fb.fp.ag.cc.initial((2, 0, 3), sine=False)
    u = c.addv(u, c.scale(sc(Q(1, 4)), c.nonlinear(u)))
    f.equal(f.tensor_pressure(f.tensor(u, u)), {}, 'CJR4: genuine generated z-independent shear has zero pressure')
    require(all(k[2] == 0 for row in u for k in row) and not u[1],
            'CJR4: complete triangular scalar receivers share the same evolving shear')
    reports.append(dict(amplitudes=['2', '0', '3'], generated=True, pressure='0',
                        scope='Analytic invariant shear/passive-scalar history'))
    return reports


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--directory', help='Raw complete velocity-prefix slab archive')
    parser.add_argument('--velocity-result', default=str(Path(__file__).with_name('finer_pressure_prefix_results.json')))
    parser.add_argument('--out', help='Write a result receipt; omitted runs do not overwrite archived evidence')
    args = parser.parse_args()
    result = dict(scalar_and_symmetry=scalar_and_symmetry_checks(), family=family_coefficients(),
                  degenerate_calibrations=degenerate_checks(),
                  fixtures=[physical_fixture(amplitudes, viscosity, generated)
                            for amplitudes, viscosity, generated in [
                                ((1, 1, 1), Q(1, 7), False), ((Q(1, 4), 1, 1), Q(1, 5000), False),
                                ((3, 1, 1), Q(1, 5000), False), ((-1, 2, -3), Q(1, 7), True),
                                ((1, 0, 1), Q(1, 7), True)]])
    if args.directory:
        result['actual_history'] = endpoint_certificate(args.directory, args.velocity_result)
    result['source_sha256'] = hashlib.sha256(Path(__file__).read_bytes()).hexdigest()
    result['dependencies_sha256'] = dependencies()
    if args.out:
        Path(args.out).write_text(json.dumps(result, indent=2)+'\n')
    print(json.dumps(dict(status='Exact convex receiver checks passed',
                          physical_fixtures=len(result['fixtures']),
                          actual_history=result.get('actual_history', {}).get('status', 'Not replayed; raw archive required'))))


if __name__ == '__main__':
    main()
