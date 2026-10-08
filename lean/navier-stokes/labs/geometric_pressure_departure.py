#!/usr/bin/env python3
"""Joint pressure depletion, compatible reversal and complete mixed payment.

Complete rational Fourier calculations check the uniform two-shape law,
opposite compatible higher-fluid pressure returns and actual viscous time
derivatives. Scalar certificates support an all-amplitude joint-component
stochastic payment and a separate complete small-data pressure payment. Local PDE transfer,
full-history inequalities and stochastic identification are analytic, not
new Lean theorems. Arbitrary-data history control remains open.
"""

from fractions import Fraction as Q
import hashlib
import itertools
import json
from pathlib import Path

import sympy as sy

import pressure_parent_memory as pm
import paired_stretching_history as ep

ag, f, c, m, hr, ap = pm.ag, pm.f, pm.c, pm.m, pm.hr, pm.ap
require, scalar = pm.require, pm.scalar

HIGH = (Q(243, 1408), Q(36823055471, 355816581120), Q(723797, 14446080))
LOW = (Q(0), Q(41, 2240), Q(601, 39424))
PLUS = (Q(48095021, 8778369600), -Q(507319032, 8778369600))
MINUS = (-Q(28085993, 479278800), -Q(66410168, 479278800))


def shapes():
    sin, cos = [], []
    for axis in range(3):
        k = tuple(int(j == axis) for j in range(3))
        component = (axis+1) % 3
        polar = tuple(int(j == component) for j in range(3))
        sin.append(ap.wave(k, polar, sine=True)[component])
        cos.append(ap.wave(k, polar)[component])
    sx, sy_, sz = sin
    cx, cy, cz = cos
    G = [f.mul(cx, f.mul(sy_, cz)), f.scale(-2, f.mul(sx, f.mul(cy, cz))),
         f.scale(-1, f.mul(sx, f.mul(sy_, sz)))]
    S = c.scale(scalar(Q(1, 2)), c.addv(ap.wave((1, 2, 0), (0, 0, 1), sine=True),
                                     ap.wave((1, -2, 0), (0, 0, 1), sine=True)))
    for q, eigenvalue in ((G, 3), (S, 5)):
        f.equal(f.trace(f.jac(q)), {}, 'Both genuine joint shapes are incompressible')
        hr.same(m.lap(q), c.scale(-eigenvalue, q), 'Both complete shape heat eigenvalues')
        require(all(sum(k) % 2 for row in q for k in row),
                'The genuine shape is antiperiodic under the common half translation')
    hr.same(c.nonlinear(S), [{}, {}, {}], 'The organized shear has no projected source')
    require(pm.energy(G) == Q(3, 4) and pm.energy(S) == Q(1, 4),
            'Complete physical shape norms use normalized volume')
    return G, S


def polynomial(values, degree, label):
    z = sy.symbols('z', real=True)
    require(len(values) == degree+1 and len({x for x, _ in values}) == degree+1,
            'Exact unisolvence for the stated complete homogeneous degree')
    # The degree follows from the full functional, not from sampled signs:
    # pressure is quadratic, its weight cubic and the NS tangent quadratic.
    p = sy.Poly(sy.interpolate([(x, sy.Rational(str(y))) for x, y in values], z), z)
    require(p.degree() <= degree, label)
    return p


def joint_shape_law(G, S):
    values, low_values, rows = [], [], []
    for y in range(-3, 4):
        q = c.addv(G, c.scale(scalar(y), S))
        n = c.nonlinear(q)
        h, ell = pm.pressure_rate(q, m.high(n)), pm.pressure_rate(q, m.low(n))
        require(pm.pressure_rate(q, n) == h+ell, 'Every nonlinear output belongs to the retained joint split')
        require(-pm.pair(m.cubic_velocity(q), hr.pressure_gradient(q)) == 0 and
                pm.pressure_rate(q, m.lap(q)) == 0,
                'The complete pressure weight and viscous variation cancel on this class')
        values.append((y, h)); low_values.append((y, ell))
        rows.append(dict(X='1', Y=str(y), higher_self_rate=str(h), low_feedback_rate=str(ell)))
    h, ell = polynomial(values, 6, 'Full degree-six higher law'), polynomial(low_values, 6, 'Full degree-six low law')
    z = h.gens[0]
    expected = lambda coeff: -sum(sy.Rational(str(a))*z**(2*i) for i, a in enumerate(coeff))
    require(sy.expand(h.as_expr()-expected(HIGH)) == 0 and
            sy.expand(ell.as_expr()-expected(LOW)) == 0,
            'The entire joint law is a sum of negative even monomials')
    for x, y in ((2, 5), (-3, 2), (0, 1), (Q(2, 7), Q(-3, 5))):
        q = c.addv(c.scale(scalar(x), G), c.scale(scalar(y), S))
        n = c.nonlinear(q)
        predicted = lambda coeff: -sum(a*x**(6-2*i)*y**(2*i) for i, a in enumerate(coeff))
        require(pm.pressure_rate(q, m.high(n)) == predicted(HIGH) and
                pm.pressure_rate(q, m.low(n)) == predicted(LOW),
                'Unused complete fields reconstruct the homogeneous two-variable law')
    require(all(a > 0 for a in HIGH) and all(a >= 0 for a in LOW),
            'Uniform strict self-depletion when X is nonzero')
    onset = -sum(a*Q(1, 6)**(6-2*i)*Q(1, 4)**(2*i) for i, a in enumerate(HIGH))
    require(onset == Q(-4737632297, 335373301186560),
            'The complete uniform law retains the independently accepted actual onset')
    return dict(fixtures=rows, higher_negative_coefficients=list(map(str, HIGH)),
                low_negative_coefficients=list(map(str, LOW)),
                all_real_law='DP(XG+YS)[P>2N(XG+YS)]=-aX^6-bX^4Y^2-cX^2Y^4, a,b,c>0',
                scope='Exact complete joint field law; its evolving shape class is not NS invariant')


def full_viscous_profile(G, S):
    units = [ag.cc.initial(tuple(int(i == j) for i in range(3)), sine=True) for j in range(3)]
    first = c.nonlinear(ag.cc.initial((1, 1, 1), sine=True))
    hr.same(m.high(c.linearized(units[0], first)), c.scale(scalar(Q(1, 2)), S),
            'The complete first forcing leg supplies the band-five shear')
    hr.same(m.high(c.linearized(units[1], first)), c.scale(scalar(Q(1, 3)), G),
            'The complete second forcing leg supplies the band-three joint vortex')
    hr.same(c.linearized(units[2], first), [{}, {}, {}], 'The remaining polarized leg vanishes')
    rows = []
    for amps in ((1, 1, 1), (2, 3, 5), (-2, 1, -3)):
        initial = ag.cc.initial(amps, sine=True)
        hr.same(c.nonlinear(initial), c.scale(amps[0]*amps[2], first),
                'The first full physical source retains the original parent product')
        heat = {k: tuple({(1, 0): Q(str(row.get(k, f.ZERO).y))} if row.get(k, f.ZERO) else {}
                         for row in initial) for k in ag.cp.h.modes(initial)}
        U, _, _ = ep.evolve_amplitudes(heat, 3)
        whole = {k: v for k, v in U[3].items() if sum(x*x for x in k) > 2}
        X = {(3, 2): Q(amps[0]*amps[1]*amps[2], 6)}
        Y = {(3, 1): Q(amps[0]**2*amps[2], 4),
             (3, 0): Q(-amps[0]**2*amps[2], 8), (5, 0): Q(amps[0]**2*amps[2], 8)}
        predicted = {}
        for k in set().union(*G, *S):
            predicted[k] = tuple(ep.add(ep.scale(Q(str(G[j].get(k, f.ZERO).y)), X),
                                       ep.scale(Q(str(S[j].get(k, f.ZERO).y)), Y)) for j in range(3))
        require(whole == predicted, 'Every third-coefficient mode and viscous clock term reconstructs')
        rows.append(dict(amplitudes=amps, complete_higher_modes=len(whole)))
    return dict(fixtures=rows,
                physical_clock='tau=nu*t; X=ABC*tau^2*exp(-3tau)/(6nu^2); Y=A^2C*exp(-3tau)*(2tau-1+exp(-2tau))/(8nu^2)',
                meaning='The complete third solution-map coefficient, not a closed finite-amplitude NS trajectory')


def stretching_rate(u, tangent):
    return pm.gradient_pair(tangent, c.nonlinear(u))+pm.pair(c.scale(-1, m.lap(u)), c.linearized(u, tangent))


def dilate(u, frequency):
    return [{tuple(frequency*x for x in k): a for k, a in row.items()} for row in u]


def half_phase_shift(u):
    return [{k: a*f.II**sum(k) for k, a in row.items()} for row in u]


def compatible_geometry(G, S):
    R2 = [G[0], {}, f.scale(-1, G[2])]
    R1 = c.scale(scalar(Q(1, 2)), c.addv(G, R2))
    hr.same(c.addv(c.scale(2, R1), c.scale(-1, R2)), G,
            'The leading vortex is one joint direction in the complete compatible space')
    named = list(map(half_phase_shift, (R1, R2)))
    modes = sorted(k for k in itertools.product((-1, 0, 1), repeat=3) if sum(x*x for x in k) == 3)
    basis = []
    for k in modes:
        if next(x for x in k if x) < 0:
            continue
        for v in sy.Matrix([k]).nullspace():
            for sine in (False, True):
                basis.append(ap.wave(k, tuple(map(int, v)), sine=sine))
    constraints = sy.Matrix.vstack(*(sy.Matrix.hstack(*(
        ag.coordinates(c.addv(ag.cp.transform(u, d, t), c.scale(-1, u)), modes) for u in basis))
        for d, t in ag.cp.SYMMETRIES))
    require(len(basis) == 16 and constraints.rank() == 14 and len(constraints.nullspace()) == 2,
            'The ENTIRE band-three fixed space has two joint degrees of freedom')
    for u in named+[half_phase_shift(S)]:
        for d, t in ag.cp.SYMMETRIES:
            hr.same(ag.cp.transform(u, d, t), u, 'Every retained named shape obeys the actual benchmark symmetries')
    columns = sy.Matrix.hstack(*(ag.coordinates(u, modes) for u in named))
    require(columns.rank() == 2, 'Both independent directions reconstruct the complete band-three fixed space')
    rows = []
    for beta in (Q(1, 2), Q(-3, 2)):
        q = c.addv(R1, c.scale(scalar(beta), R2), c.scale(scalar(8), S))
        n = c.nonlinear(q)
        higher, full = pm.pressure_rate(q, m.high(n)), pm.pressure_rate(q, n)
        require(pm.energy(q) == Q(263, 16), 'The two compatible orientations have equal complete original energy')
        require(-pm.pair(m.cubic_velocity(q), hr.pressure_gradient(q)) == pm.pressure_rate(q, m.lap(q)) == 0,
                'The full compatible pressure and heat variations vanish initially')
        for nu in (Q(1), Q(2, 7)):
            jets, _ = ag.gp.velocity_time_jets(q, scalar(nu), 1)
            require(pm.pressure_rate(q, jets[1]) == full and
                    pm.pressure_rate(q, m.high(jets[1])) == higher,
                    'A complete actual viscous jet retains both full and higher-fluid pressure rates')
        qc = half_phase_shift(q)
        for d, t in ag.cp.SYMMETRIES:
            hr.same(ag.cp.transform(qc, d, t), qc, 'The actual data lie in the same joint symmetry class')
        require(pm.pressure_rate(qc, c.nonlinear(qc)) == full,
                'Translation back to the original cosine benchmark preserves its pressure rate')
        rows.append(dict(alpha='1', beta=str(beta), shear='8', original_energy='263/16',
                         higher_self_rate=str(higher), complete_actual_pressure_rate=str(full)))
    require(Q(rows[0]['higher_self_rate']) > 0 > Q(rows[1]['higher_self_rate']) and
            Q(rows[0]['complete_actual_pressure_rate']) > 0 > Q(rows[1]['complete_actual_pressure_rate']),
            'The complete compatible space permits both pressure signs at equal energy')
    return R1, R2, dict(full_real_dimension=16, constraint_rank=14, joint_fixed_dimension=2,
                        opposite_sign_data=rows,
                        scope='Actual symmetry-compatible initial data. Reachability from the original three-mode datum is not asserted.')


def complete_mixed_payment(R1, R2, S):
    q = half_phase_shift(c.addv(R1, c.scale(scalar(Q(1, 2)), R2), c.scale(8, S)))
    p = c.addv(*(c.scale(scalar(a), b) for a, b in zip((Q(2), Q(-1), Q(3, 2)), ap.parent_shapes()[0][:3])))
    rows = []
    for frequency in (1, 4, 16):
        r = m.symmetrize(ap.wave((3*frequency, 2*frequency, frequency), (2, -3, 0), sine=True))
        require(any(r), 'The retained finer fluid has nonzero complete motion')
        rho, u = c.addv(q, r), c.addv(p, q, r)
        require(pm.pair(q, r) == pm.gradient_pair(q, r) == 0,
                'The exact spectral-shape projection preserves both energy and derivative orthogonality')
        mixed = c.addv(hr.pressure_gradient(rho), c.scale(-1, hr.pressure_gradient(r)))
        representative = hr.adv(c.addv(c.scale(2, rho), c.scale(-1, q)), q)
        hr.same(mixed, c.scale(-1, hr.projection(representative)),
                'The full mixed canonical pressure retains both shared directions and every output')
        for j in range(3):
            raw = c.addv(hr.adv(pm.derivative(c.addv(c.scale(2, rho), c.scale(-1, q)), j), q),
                         hr.adv(c.addv(c.scale(2, rho), c.scale(-1, q)), pm.derivative(q, j)))
            hr.same(pm.derivative(mixed, j), c.scale(-1, hr.projection(raw)),
                    'Every mixed-source derivative retains the velocity and shape Hessian')
        E, Z, cost = pm.energy(u), pm.gradient_pair(u, u), pm.gradient_pair(mixed, mixed)
        require(Z >= E and cost <= 1560*E*Z and cost > 0,
                'One original kinetic price pays the COMPLETE informative joint pressure derivative')
        rows.append(dict(frequency=frequency, original_energy=str(E), gradient_energy=str(Z),
                         complete_mixed_pressure_gradient_cost=str(cost), paid_rate=str(1560*E*Z)))
    require(len({row['original_energy'] for row in rows}) == 1,
            'The fixed joint price retains the same energy as the finer motion concentrates')
    return dict(complete_fixtures=rows, geometry_constants=[44, 172, 1560],
                actual_stock='R_mix=390E(t)^2/nu; R_mixprime+||grad(b(rho)-b(r))||2^2<=0',
                full_stochastic_price='M_mix=96 C_Nash S E0/nu, all amplitudes and ALL available prefixes',
                consumer='I_rho=I_r+I_mix on the SAME actual paths; if ||I_r||infinity<=K_r(original,nu,H), then K_I<=K_r+M_mix',
                scope='Analytic complete physical payment; full finer resultant I_r remains open')


def transverse_laws(S):
    rows = []
    for polar, coefficients, gcoefficient in (((-1, 0, 1), PLUS, Q(61, 56)),
                                             ((0, 1, -1), MINUS, Q(11, 20))):
        T = ap.wave((1, 1, 1), polar)
        require(pm.energy(T) == 1 and not any(c.nonlinear(T)), 'The transverse wave has its genuine kinetic norm')
        require(not any(m.symmetrize(half_phase_shift(T))),
                'The generic near-shear example is outside the benchmark fixed symmetry class')
        values = []
        for delta in range(-3, 4):
            u = c.addv(S, c.scale(scalar(delta), T))
            n = c.nonlinear(u)
            value = pm.pressure_rate(u, n)
            values.append((delta, value))
            require(pm.pressure_rate(u, m.lap(u)) == 0 and
                    -pm.pair(m.cubic_velocity(u), hr.pressure_gradient(u)) == 0,
                    'The complete initial pressure and viscous variation vanish')
            require(stretching_rate(u, n) == gcoefficient*delta**2,
                    'The full ordinary stretching return retains every output')
        p = polynomial(values, 6, 'Entire actual transverse pressure law')
        z = p.gens[0]
        require(sy.expand(p.as_expr()-sum(sy.Rational(str(a))*z**(2+2*i)
                                        for i, a in enumerate(coefficients))) == 0,
                'The complete pressure law retains both quadratic and quartic perturbation terms')
        fixtures = []
        for delta in (Q(1, 10), Q(1, 100), Q(-2, 7)):
            u = c.addv(S, c.scale(scalar(delta), T))
            n = c.nonlinear(u)
            predicted = sum(a*delta**(2+2*i) for i, a in enumerate(coefficients))
            require(pm.pressure_rate(u, n) == predicted and pm.energy(u) == Q(1, 4)+delta**2,
                    'Unused exact fields verify the common original energy and orientation-dependent return')
            for nu in (Q(1), Q(2, 7)):
                jets, _ = ag.gp.velocity_time_jets(u, scalar(nu), 1)
                require(pm.pressure_rate(u, jets[1]) == predicted,
                        'An independent full positive-viscosity NS jet retains the pressure sign')
                literal = sum(Q(str(ag.gp.literal_triple(*args))) for args in
                              ((jets[1], u, u), (u, jets[1], u), (u, u, jets[1])))
                require(literal == stretching_rate(u, jets[1]) == gcoefficient*delta**2,
                        'Independent literal vorticity and gradient rates agree on the actual viscous jet')
            embedded = c.scale(scalar(3), dilate(u, 2))
            n_embed = c.nonlinear(embedded)
            require(not any(m.low(embedded)) and not any(m.low(n_embed)),
                    'Every complete output respects the spatial lattice and the initially empty visible parent')
            _, _, source, _, _ = pm.material_source(embedded)
            hr.same(source, [{}, {}, {}], 'The complete material parent source is zero in the lattice fixture')
            require(pm.pressure_rate(embedded, n_embed) == 3**6*2**2*predicted and
                    stretching_rate(embedded, n_embed) == 3**4*2**4*gcoefficient*delta**2,
                    'Both actual production rates retain their amplitude and spatial scalings')
            require(pm.pressure_rate(embedded, m.lap(embedded)) == 0,
                    'Spatial dilation retains the complete initial viscous cancellation')
            J = sum((sum(x*x for x in k)**3*(a.x*a.x+a.y*a.y)
                     for row in embedded for k, a in row.items()), f.ZERO.x)
            require(Q(str(J)) == 3**2*2**6*(Q(125, 4)+27*delta**2),
                    'The original high-order resource of the actual datum is explicit')
            require(pm.gradient_pair(hr.pressure_gradient(embedded), hr.pressure_gradient(embedded))
                    <= 168*Q(str(J))**2,
                    'The full differentiated pressure source has the stated higher-data price')
            fixtures.append(dict(delta=str(delta), original_energy=str(pm.energy(u)),
                                 actual_pressure_rate=str(predicted), actual_stretching_rate=str(gcoefficient*delta**2),
                                 initial_pressure_gradient_cost=str(pm.energy(hr.pressure_gradient(u)))))
        rows.append(dict(polarization=polar, pressure_coefficients=list(map(str, coefficients)),
                         stretching_coefficient=str(gcoefficient), fixtures=fixtures))
    require(PLUS[0]+PLUS[1]/16 > 0 and all(a < 0 for a in MINUS),
            'For every 0<|delta|<=1/4 the two actual pressure returns have opposite signs')
    return dict(orientations=rows,
                actual_local_transfer='P(t)=d_delta*t+O(t^2), g(t)=c_delta*t+O(t^2); every fixed nu>0',
                parent_history='Translation uniqueness preserves KZ^3 for K>=2, so p=h_p=0 on ALL available prefixes',
                scope='Actual PDE initial derivatives and analytic local-flow transfer; initial higher fluid is nonempty')


def scalar_payment():
    J, D, nu, B, H, tau, lam, K = sy.symbols('J D nu B H tau lam K', positive=True)
    pi_upper = Q(22, 7)
    require(4*pi_upper**2+pi_upper**4/45 < 42,
            'Complete max-norm shells give a finite domain lattice constant below forty-two')
    require(16*16*42*16 == 172032 and 52**2 > 16*168,
            'The datum-fixed smallness and stochastic impulse constants are conservative')
    require(8*3+4*5 == 44 and 8*9+4*25 == 172 and 87**2 > 44*172,
            'The entire joint shape support supplies its complete gradient and Hessian constants')
    require(4*(44+172)+8*87 == 1560 and 56**2 > 3120 and 40**2 > 1560,
            'The full mixed derivative and absolute stochastic price are conservative')
    mixed_stock = 390*J**2/nu
    require(sy.simplify(sy.diff(mixed_stock, J)*(-2*nu*D)+1560*J*D) == 0,
            'Actual kinetic dissipation pays the complete mixed geometric pressure at every amplitude')
    stock = 84*J**2/nu
    require(sy.simplify(sy.diff(stock, J)*(-nu*D)+168*J**2+168*J*(D-J)) == 0,
            'The complete small-data pressure reserve retains the full viscous slack')
    defect = 336*J*B/nu-168*J*D
    require(sy.simplify(sy.diff(stock, J)*(-2*nu*D+2*B)+168*J**2+
                       168*J*(D-J)-defect) == 0,
            'At arbitrary amplitude the exact nonlinear high-order defect is retained')
    require(sy.simplify(defect.subs(B, nu*D/2)) == 0,
            'Established small-data absorption pays the whole defect')
    age = sy.symbols('age', positive=True)
    kernel_price = sy.integrate((1+(nu*age)**(-sy.Rational(1, 4)))**2, (age, 0, H))
    require(sy.simplify(kernel_price-H-sy.Rational(8, 3)*nu**(-sy.Rational(1, 4))*H**sy.Rational(3, 4)
                       -2*sy.sqrt(H/nu)) == 0,
            'The actual finite-horizon pressure kernel retains its compact-domain term')
    v, d = sy.symbols('v d', positive=True)
    # Uniform local PDE constants are supplied by the analytic comparison,
    # not by these scalar powers. The parent action is zero on this example.
    lower = (sy.Rational(4, 5)*v*tau**2*lam**sy.Rational(8, 5)
             -sy.Rational(4, 5)*nu*K*d*tau*lam**sy.Rational(3, 5))
    require(sy.simplify(lower-sy.Rational(4, 5)*tau*lam**sy.Rational(3, 5)*(v*tau*lam-nu*K*d)) == 0,
            'A large finite amplitude pays neither its signed pressure burst nor its resultant from zero parent action alone')
    return dict(smallness='J0<=nu^2/172032; J=||(-Delta)^(3/2)u||2^2',
                actual_source_bound='||grad b(P>2u)||2^2<=168J^2, including every pressure output',
                complete_pressure_reserve='R_b=84J^2/nu>=0; R_bprime+||grad b||2^2<=0 in the established small-data regime',
                stochastic_absolute_price='M_b=52 C_Nash S J0/nu, before ALL available same-datum prefixes',
                actual_logarithm='V_b=2nu log E_backward exp(theta integral |b|); the actual higher pressure source and full drift are retained',
                continuation='||I_rho||infinity<=M_b; combine with PPM10, or ||u||infinity<=||u0||infinity+M_b in the lattice example',
                unpaid_full_defect='R_bprime+||grad b||2^2<=(336/nu)J B3-168J D3, B3=<(-Delta)^3u,N(u)>',
                boundary='No arbitrary-data defect payment or whole-space transfer is proved; no zero-parent-action domination without a higher-data reserve',
                certification='Scalar certificates; full PDE, stochastic histories and uniform local comparisons are analytic')


def main():
    G, S = shapes()
    R1, R2, recognized = compatible_geometry(G, S)
    return dict(joint_shape_law=joint_shape_law(G, S),
                complete_viscous_profile=full_viscous_profile(G, S),
                recognized_compatible_geometry=recognized,
                complete_joint_pressure_payment=complete_mixed_payment(R1, R2, S),
                actual_transverse_departures=transverse_laws(S),
                physical_pressure_payment=scalar_payment(),
                source_sha256=hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
                status='Exact complete identities and scalar certificates. Analytic actual-flow and stochastic results, not newly Lean-certified. Arbitrary-data R3/T3 goal open.')


if __name__ == '__main__':
    print(json.dumps(main(), indent=2, sort_keys=True))
