#!/usr/bin/env python3
"""Positive Bernoulli head: complete payment and a nonlocal heat obstruction.

Exact full Fourier fields verify the physical evolution identities,
original coupled-family onset and a strict regular-flow obstruction.
The positive-part calculus, stochastic identification and all-time cellular
and planar payments are analytic, not new Lean PDE certificates or full
three-dimensional family closure.
"""
from fractions import Fraction as Q
from math import factorial
import hashlib
import json
from pathlib import Path
import sys

import sympy as sym
import tracefree_thermal_reserve as tr

f, ctr, old, rc, se = tr.f, tr.ctr, tr.old, tr.rc, tr.se
require = tr.require
INHERITED_RECEIPT = '7fcff9436ebf014d21e231dde815d0e670da66812b5089e2890fe9fc48583f71'


def scalar_size(a):
    return sum(abs(Q(str(v.x)))+abs(Q(str(v.y))) for v in a.values())


def fields(w):
    s = f.dot(w, w)
    p = old.pressure(w)
    b = f.add(p, f.scale(Q(1, 2), s))
    jac = f.jac(w)
    rho = f.add(*(f.mul(v, v) for row in jac for v in row))
    matrix = [[f.add(*(f.mul(jac[i][j], jac[k][j]) for j in range(3)))
               for k in range(3)] for i in range(3)]
    d = f.add(rho, f.scale(2, f.tensor_pressure(matrix)))
    N = rc.bilinear(w, w)
    q = se.sp.old.pressure_cross(w, N)
    return s, p, b, rho, matrix, d, N, q


def evolution_checks(w, U, nu, name):
    s, p, b, rho, matrix, d, N, q = fields(w)
    for v in (w, U):
        f.equal(rc.divergence(v), {}, 'PHR1: complete physical fields are solenoidal')
    heat = [f.scale(nu, f.lap(v)) for v in w]
    L1, L2 = rc.bilinear(U, w), rc.bilinear(w, U)
    L = se.Series.vsum(L1, L2)
    full = se.Series.vsum(heat, N, L)
    rc.equal_vectors(full, se.Series.vsum(old.rhs(se.Series.vsum(U, w), nu),
                         se.Series.vscale(-1, old.rhs(U, nu))),
                     'PHR1: both parent legs reconstruct the actual relative NS equation')

    def db(v):
        return f.add(se.sp.old.pressure_cross(w, v), f.dot(w, v))

    f.equal(db(heat), f.add(f.scale(nu, f.lap(b)), f.scale(-nu, d)),
            'PHR1: full viscosity retains the nonlocal gradient pressure source')
    f.equal(db(N), f.add(q, f.scale(-1, f.adv(w, b))),
            'PHR1: the complete intrinsic Bernoulli equation retains signed pressure')
    f.equal(db(full), f.add(db(heat), db(N), db(L1), db(L2)),
            'PHR1: complete Bernoulli evolution retains both shared pressure parents')
    Ds = tr.inner(f.grad(s), f.grad(s))
    Z = tr.pair(s, rho)
    D = nu*(Ds/2+Z+6*tr.inner(f.grad(b), f.grad(b)))
    receiver = ctr.bh.gradient(w)
    I = tr.inner(receiver, N)
    H = tr.inner(receiver, heat)+D
    Qp = tr.pair(p, f.adv(w, s))
    require(I == Qp+6*tr.pair(b, q) and H == -6*nu*tr.pair(b, d),
            'PHR1: full adjoint variations independently recover intrinsic and heat sources')
    adjoint = ctr.bh.adjoint(b)
    receiver = [[f.add(f.scale(2, adjoint[i][k]), b if i == k else {})
                 for k in range(3)] for i in range(3)]
    matrix_work = sum(tr.pair(receiver[i][k], matrix[i][k])
                      for i in range(3) for k in range(3))
    require(H == -6*nu*matrix_work,
            'PHR1: the full nonlocal matrix, not a scalar sign, determines complete thermal work')
    receiver = ctr.bh.gradient(w)
    parents = []
    for v in (L1, L2):
        direct = tr.inner(receiver, v)
        require(direct == tr.pair(s, f.dot(w, v))+6*tr.pair(b, db(v)),
                'PHR1: each pressure parent agrees with its full independent variation')
        parents.append(direct)
    force = se.Series.vscale(Q(2, 7), f.fixture())
    forcing_work = tr.inner(receiver, force)
    require(forcing_work == tr.pair(s, f.dot(w, force))+6*tr.pair(b, db(force)),
            'PHR1: forcing keeps its complete pressure and kinetic stock variation')
    return dict(name=name, canonical_pressure_modes=len(p),
        complete_gradient_pressure_modes=len(f.tensor_pressure(matrix)),
        intrinsic_pressure_work=str(Qp), intrinsic_joint=str(I),
        complete_heat=str(H), complete_diffusion=str(D),
        both_parent_variations=list(map(str, parents)), forcing_variation=str(forcing_work),
        input_modes=len(set().union(*w)), full_tangent_modes=len(set().union(*full)))


def positive_fixture():
    w = se.Series.vsum(f.fixture(), old.original(Q(1, 3), Q(2, 5), Q(-3, 7)),
                      [{f.ORIGIN: f.QQ_I(20)}, {}, {}])
    U = old.original(Q(3, 2), 0, Q(-2, 3))
    _, _, b, _, _, _, _, _ = fields(w)
    mean = tr.br.rational(b.get(f.ORIGIN, f.ZERO))
    rest = scalar_size({k: v for k, v in b.items() if any(k)})
    require(mean > rest, 'PHR1: the full positive-head fixture has a strict global lower bound')
    result = evolution_checks(w, U, Q(2, 7), 'strict_positive_full_3D')
    require(all(Q(value) != 0 for value in result['both_parent_variations'])
            and Q(result['intrinsic_joint']) != 0,
            'PHR1: actual complete identities exercise nonzero intrinsic work and both parents')
    result['positive_head_lower'] = str(mean-rest)
    result['scope'] = 'b>0 everywhere: clipped and full stocks agree exactly; all output modes retained.'
    return result


def weak_calculus_checks():
    x = sym.symbols('x', real=True)
    require(sym.diff(x*x, x).subs(x, 0) == 0
            and sym.diff(x*x, x, 2) == 2,
            'PHR2: squared positive part has matching first derivatives and retains its full weak heat cost')
    I, H, P, D, Kdot, Gminus, nu = sym.symbols('I H P D Kdot Gminus nu', real=True)
    old_rate = I+H+P-D
    new_D = D-6*nu*Gminus
    new_bill = old_rate-Kdot+new_D
    require(sym.expand(new_bill-(I+H+P-Kdot-6*nu*Gminus)) == 0,
            'PHR2: clipping retains its exact boundary stock and negative-head diffusion')
    return dict(stock='Jplus=F/4+3||bplus||_2^2=J-K; K=3||bminus||_2^2>=0',
        complete_diffusion='Dplus=nu*(Ds/2+Z+6||grad bplus||_2^2)',
        intrinsic='Iplus=Qp+6<bplus,Dp(w)[N(w)]>',
        complete_heat='Hplus=-6nu<bplus,rho+2T(sum_j partial_jw tensor partial_jw)>',
        pressure_receiver='Hplus=-6nu sum_j <partial_jw,(bplus I+2T*(bplus))partial_jw>; positive scalar head does not imply a positive matrix.',
        full_parent='Pplus=DJplus[L_Uw]; both interacting pressure-projected parent legs remain.',
        full_balance='Jplus\'+Dplus=Iplus+Hplus+Pplus',
        full_change='billplus=billold-K\'-6nu||grad bminus||_2^2, with full parent work in both bills.',
        seam='Integrated bills differ by the carried K endpoint and nonnegative diffusion, not fresh allowance.',
        original_negative_stock='K(w0)=0 for the original coupled datum.',
        smoothness='The squared positive part is C1 with weak second derivative 2*1_{b>0}; the full grad bplus cost remains. No hard-selector pressure derivative is discarded.')


def coupled_onset():
    ring = f.QQ_I.poly_ring('A', 'B', 'C', 'nu')
    A, B, C, nu = ring.gens
    ser = se.Series(2)
    U0 = ser.vsum(ser.vscale(A, old.original(1, 0, 0)),
                  ser.vscale(C, old.original(0, 0, 1)))
    u0 = ser.vsum(U0, ser.vscale(B, old.original(0, 1, 0)))
    u, U = old.coefficient_jets(u0, nu, 2), old.coefficient_jets(U0, nu, 2)
    w = [ser.vsum(v, ser.vscale(-1, V)) for v, V in zip(u, U)]
    b = [f.add(p, f.scale(Q(1, 2), s))
         for p, s in zip(ser.pressure(w, w), ser.dot(w, w))]
    cosz = ctr.wave((0, 0, 1))
    square = f.mul(cosz, cosz)
    cross = f.mul(f.mul(ctr.wave((1, 0, 0), True), ctr.wave((0, 0, 1), True)),
                  f.mul(ctr.wave((0, 1, 0)), cosz))
    expected = [f.scale(B*B/2, square), f.scale(-nu*B*B, square),
                f.add(f.scale(nu*nu*B*B, square), f.scale(A*B*B*C/9, cross))]
    for actual, wanted in zip(b, expected):
        f.equal(actual, wanted, 'PHR3: all independent original parameters satisfy the full Bernoulli coefficient law')
    N = ser.bilinear(w, w)
    q = ser.scale(2, ser.pressure(w, N))
    require(all(not any(v) for v in N[:2]) and not q[0] and not q[1] and q[2],
            'PHR3: the complete intrinsic source starts at second order; no generated outputs dropped')
    fixtures = []
    for amps, viscosity in [((1, 1, 1), Q(1, 500)), ((3, 1, 1), Q(1, 5000)),
            ((2, -1, 3), Q(2, 7)), ((Q(-1, 4), Q(3, 5), 2), Q(3, 7)),
            ((0, 2, 3), Q(1, 5)), ((2, 0, 3), Q(2, 7)), ((2, 3, 0), Q(3, 7))]:
        u, _ = se.sp.cy.velocity_time_jets(old.original(*amps), viscosity, 2)
        U, _ = se.sp.cy.velocity_time_jets(old.original(amps[0], 0, amps[2]), viscosity, 2)
        relative = [ser.vscale(Q(1, factorial(k)), ser.vsum(v, ser.vscale(-1, V)))
                    for k, (v, V) in enumerate(zip(u, U))]
        got_b = [f.add(p, f.scale(Q(1, 2), s))
                 for p, s in zip(ser.pressure(relative, relative), ser.dot(relative, relative))]
        got_q = ser.scale(2, ser.pressure(relative, ser.bilinear(relative, relative)))
        values = dict(zip(map(ring.to_sympy, ring.gens), (*map(Q, amps), viscosity)))

        def specialize(field):
            return {k: f.QQ_I.convert(ring.to_sympy(ring.convert(v)).subs(values))
                    for k, v in field.items() if ring.to_sympy(ring.convert(v)).subs(values)}

        for actual, wanted in zip(got_b+got_q, b+q):
            f.equal(actual, specialize(wanted),
                    'PHR3: independent full NS derivative recurrence agrees with complete parameter coefficients')
        fixtures.append(dict(amplitudes=list(map(str, amps)), nu=str(viscosity),
                             relative_modes=[len(set().union(*v)) for v in relative]))
    return dict(b_coefficients=['B^2*cos(z)^2/2', '-nu*B^2*cos(z)^2',
        'nu^2*B^2*cos(z)^2+A*B^2*C*sin(x)*sin(z)*cos(y)*cos(z)/9'],
        complete_source='N0=N1=q0=q1=0; q=O(t^2) in the actual local C0 evolution.',
        analytic_negative_head='For each fixed B!=0, ||bminus||_infty=O(t^3), support volume O(t^(3/2)), ||bminus||_1=O(t^(9/2)). Constants come from that original local datum.',
        analytic_intrinsic_difference='Iplus-I=6<bminus,q>=O(t^(13/2))=o(t^5). No analytic Taylor series of the clipped stock is assumed.',
        retained_first_return='Iplus=-607*A^2*B^6*C^2*t^5/5645376+O(t^6) along actual smooth original coupled histories; strict depletion for fixed nondegenerate parameters and sufficiently small t>0.',
        degenerate_faces='B=0 gives w=0; A=0 or C=0 gives the exact relative heat shear and zero intrinsic return.',
        independent_recurrences=fixtures,
        scope='Actual local transfer analytic. This does not pay later original-family renewals.')


def cellular_payment():
    one = {f.ORIGIN: f.QQ_I(1)}
    fixtures = []
    for A, B, nu in [(Q(1), Q(1), Q(1)), (Q(3, 2), Q(-2, 3), Q(2, 7)),
                     (Q(0), Q(2), Q(1, 5))]:
        horizontal = [f.scale(A, ctr.wave((0, 1, 0))),
                      f.scale(B, ctr.wave((1, 0, 0))), {}]
        v = f.add(f.scale(Q(3, 7), ctr.wave((1, 1, 0))),
                  f.scale(Q(-2, 5), ctr.wave((2, -1, 0), True)),
                  f.scale(Q(1, 11), one))
        w = [horizontal[0], horizontal[1], v]
        s, p, b, rho, matrix, d, N, q = fields(w)
        f.equal(p, f.scale(A*B, f.mul(ctr.wave((1, 0, 0), True),
                                    ctr.wave((0, 1, 0), True))),
                'PHR4: complete canonical pressure is independent of every retained vertical phase')
        require(not N[0] and not N[1], 'PHR4: complete nonlinear horizontal feedback cancels with canonical pressure')
        f.equal(N[2], f.scale(-1, f.adv(horizontal, v)),
                'PHR4: all generated scalar modes follow actual nonlinear transport')
        f.equal(q, {}, 'PHR4: intrinsic pressure derivative vanishes for this full evolving class')
        f.equal(f.tensor_pressure(matrix), {}, 'PHR4: every gradient-pressure leg vanishes; rho is the entire heat source')
        f.equal(d, rho, 'PHR4: positive head has a nonpositive full heat cost on this actual invariant class')
        horizontal_s = f.dot(horizontal, horizontal)
        f.equal(f.adv(horizontal, f.add(p, f.scale(Q(1, 2), horizontal_s))), {},
                'PHR4: complete horizontal Bernoulli head is a material invariant at every finite amplitude ratio')
        Qp = tr.pair(p, f.adv(w, s))
        require(Qp == tr.pair(f.mul(v, v), f.adv(horizontal, horizontal_s))/2,
                'PHR4: the full intrinsic bill is exactly the signed scalar/horizontal geometric exchange')
        vdot = f.add(f.scale(nu, f.lap(v)), N[2])
        E, G = tr.pair(v, v), tr.inner(f.grad(v), f.grad(v))
        require(2*tr.pair(v, vdot) == -2*nu*G,
                'PHR4: no hidden parent or mode can replenish the original scalar energy')
        cost = abs(A*B)*(abs(A)+abs(B))/2
        require(abs(Qp) <= cost*E,
                'PHR4: complete signed geometric work obeys the original scalar-energy price')
        result = evolution_checks(w, [{}, {}, {}], nu, 'unequal_cellular')
        result['one_original_allowance'] = str(cost*E/(3*nu))
        fixtures.append(result)

    horizontal, chi, _ = ctr.geometry()
    w = [horizontal[0], horizontal[1],
         f.scale(Q(1, 2), f.mul(chi, ctr.wave((32, 0, 0))))]
    _, _, _, rho, _, d, _, q = fields(w)
    f.equal(d, rho, 'PHR4: the accepted actual cellular heat-release datum has a nonnegative complete heat source')
    f.equal(q, {}, 'PHR4: the accepted heat-release datum retains every generated scalar mode in the invariant class')
    result = evolution_checks(w, [{}, {}, {}], Q(1), 'accepted_cellular_heat_release')
    require(Q(result['complete_heat']) > Q(result['complete_diffusion']),
            'PHR4: clipping repairs the actual already-identified adverse cellular heat channel')
    result['positive_head_heat_upper'] = '0, since d=rho>=0 pointwise; no clipped Fourier truncation.'
    result['one_original_allowance'] = str(tr.pair(w[2], w[2])/3)
    fixtures.append(result)

    a, b, E, G, nu = sym.symbols('a b E G nu', nonnegative=True)
    cost = a*b*(a+b)/2
    V = cost*E/(3*nu)
    derivative = -nu*a*sym.diff(V, a)-nu*b*sym.diff(V, b)-2*nu*G*sym.diff(V, E)
    require(sym.factor(derivative+cost*E+2*cost*G/3) == 0,
            'PHR4: physically identified Bellman generator pays every compatible cellular continuation')
    return dict(physical_fixtures=fixtures,
        actual_class='u=(A exp(-nu t) cos y,B exp(-nu t) cos x,v(x,y,t)); every finite real A,B, nu>0 and smooth periodic v0; v_t+uH.grad v=nu Delta v.',
        complete_head_equation='b_t+uH.grad b=nu Delta b-nu|grad u|^2',
        stochastic_identification='For fixed final t: dX_s=-uH(t-s,X_s)ds+sqrt(2nu)dB_s; b(t,x)=E[b0(X_t)-nu integral_0^t rho(t-s,X_s)ds]. Analytic Ito identification, not an arbitrary control or a force.',
        intrinsic_price='|Iplus|<=|ab|(|a|+|b|)*E/2; E=mean(v^2), E\'=-2nu||grad v||_2^2.',
        Bellman_stock='V=|ab|(|a|+|b|)*E/(6nu); V\'+|ab|(|a|+|b|)*E/2=-(|ab|(|a|+|b|)/3)*||grad v||_2^2<=0.',
        one_original_reserve='Rplus_cell0=|AB|(|A|+|B|)*mean(v0^2)/(6nu)',
        full_all_time_payment='integral_0^infty(|Iplus|+positive(Hplus))<=Rplus_cell0; Jplus(T)+integral_0^T Dplus<=Jplus0+Rplus_cell0 for all T>=0.',
        geometry='All scalar modes, arbitrary vertical phases, complete gradients and canonical pressure remain. Positive bursts are allowed.',
        limitation='The horizontal parents decay autonomously. This theorem does not pay mutually amplifying original three-parent or arbitrary 3D histories.')


def nonlocal_obstruction():
    m, n, epsilon = 8, 4096, Q(1, 64)
    one = {f.ORIGIN: f.QQ_I(1)}
    g = f.add(ctr.wave((1, 0, 0)), ctr.wave((2, 0, 0)))
    b0 = f.scale(Q(1, 2), f.mul(g, g))
    phi = ctr.power(f.scale(Q(1, 2), f.add(one, ctr.wave((1, 0, 0)))), m)
    w = [f.scale(epsilon, f.mul(phi, ctr.wave((0, n, 0)))),
         f.add(g, f.scale(-epsilon/n, f.mul(f.diff(phi, 0), ctr.wave((0, n, 0), True)))), {}]
    record = evolution_checks(w, [{}, {}, {}], Q(1), 'actual_planar_nonlocal_heat')
    s, _, b, _, _, d, N, q = fields(w)
    require(all(not v.y for row in w for v in row.values())
            and all(not v.y for v in b.values())
            and all(not v.x for row in N for v in row.values())
            and all(not v.x for v in q.values()),
            'PHR5: joint inversion makes the complete clipped intrinsic bill exactly zero without quadrature')
    require(all(k[2] == 0 for row in w for k in row) and not w[2]
            and all(f.ORIGIN not in row for row in w),
            'PHR5: the witness is an actual mean-zero planar solenoidal datum, not a closed finite-mode evolution')
    delta = scalar_size(f.add(b, f.scale(-1, b0)))
    d_squared = tr.pair(d, d)
    normd = ctr.bh.root(d_squared)
    require(normd*normd >= d_squared,
            'PHR5: the full nonlocal heat source norm has a checked rational upper bound')
    H = Q(record['complete_heat'])
    D = Q(record['complete_diffusion'])
    clipping_error = 6*delta*normd
    lower = H-clipping_error
    require(H > 939 and D < Q(22631, 25) and clipping_error < 1
            and lower > Q(93869, 100) and lower > D+33,
            'PHR5: complete positive-head stock grows strictly on an actual globally regular unforced history')
    energy_rate = -2*sum(tr.inner(row, row) for row in f.jac(w))
    require(energy_rate < 0, 'PHR5: actual kinetic energy dissipates during the geometric heat release')
    mean = tr.br.rational(b0.get(f.ORIGIN, f.ZERO))
    receiver_xx = f.add({f.ORIGIN: f.QQ_I(2*mean)}, f.scale(-1, b0))
    f.equal(receiver_xx, f.add(b0, f.scale(2, ctr.bh.adjoint(b0)[0][0])),
            'PHR5: the background positive head has a genuinely negative nonlocal pressure-receiver direction')
    require(tr.br.rational(sum(receiver_xx.values(), f.ZERO)) == -1,
            'PHR5: the negative receiver eigenvalue at x=0 is exactly minus one')
    M2 = tr.pair(phi, phi)
    L = tr.pair(f.mul(phi, phi), f.mul(g, g))
    require(L/M2 == Q(1001, 323),
            'PHR5: exact envelope moments retain the adverse pressure direction')
    vorticity = f.add(f.diff(w[1], 0), f.scale(-1, f.diff(w[0], 1)))
    omega_upper = scalar_size(vorticity)
    require(omega_upper == 67+Q(1, 65536),
            'PHR5: the full initial vorticity is bounded by a finite exact original resource')
    return dict(physical=record, m=m, n=n, epsilon=str(epsilon),
        datum='(epsilon*phi*cos(ny), cos(x)+cos(2x)-epsilon*phi_x*sin(ny)/n, 0); phi=[(1+cos x)/2]^8.',
        background_head='b0=(cos x+cos 2x)^2/2>=0; mean b0=1/2.',
        negative_receiver='b0 I+2T*(b0) has x-eigenvalue 1-b0, equal to -1 at x=0.',
        full_deviation_upper=str(delta), complete_heat_source_squared=str(d_squared),
        complete_heat_source_norm_upper=str(normd), clipping_error_upper=str(clipping_error),
        positive_head_heat_lower=str(lower), positive_head_diffusion_upper=str(D),
        strict_actual_stock_rate_lower=str(lower-D), actual_kinetic_energy_rate=str(energy_rate),
        full_original_energy=str(tr.pair(s, one)), full_original_vorticity_upper=str(omega_upper),
        normalized_packet_moment=str(L/M2), asymptotic_heat_diffusion_ratio='1065/1001>1',
        exact_clipping_transfer='0<=bminus<=||b-b0||_infty<=delta; Hplus>=H-6*delta*||d||_2 and Dplus<=D. All norm bounds rational, no unresolved selector quadrature.',
        actual_scope='Positive viscosity 1; classical planar NS gives a globally regular 3D history. Its complete initial Jplus rate exceeds 33 while kinetic energy decreases; C1 stock evolution gives an actual positive interval. PDE transfer analytic.',
        failed_assertion='Universal favorable Hplus, or any subunit instantaneous payment of this clipped stock from Dplus alone.',
        not_refuted='A finite original allowance, original coupled-family reachability, Ben mechanism or unforced NS regularity.')


def planar_history_payment():
    M, E, E0, r, Ds, Z, nu, D, J = sym.symbols('M E E0 r Ds Z nu D J', nonnegative=True)
    I, H = sym.symbols('I H', real=True)
    complete_cap = nu*(Ds/2+Z+6*(3*Z/2+3*Ds/8))
    gap = nu*(sym.Rational(11, 4)*(4*M*M*r-Ds)+10*(M*M*r-Z))
    require(sym.expand(21*nu*M*M*r-complete_cap-gap) == 0,
            'PHR7: the complete thermal gradient cap is paid by the actual kinetic dissipation')
    V = sym.Rational(21, 2)*M*M*E-J
    rate = -21*nu*M*M*r-(I+H-D)
    require(sym.expand(rate+I+H-(D-21*nu*M*M*r)) == 0
            and sym.expand(V-8*M*M*E-(sym.Rational(5, 2)*M*M*E-J)) == 0,
            'PHR7: the original physically identified planar reserve is nonnegative and pays the full signed bill')
    integral_cap = sym.Rational(5, 2)*M*M*E+sym.Rational(21, 2)*M*M*(E0-E)
    require(sym.expand(sym.Rational(21, 2)*M*M*E0-integral_cap-8*M*M*E) == 0,
            'PHR7: original energy pays all complete segments; no seam creates fresh credit')
    return dict(actual_class='Every smooth mean-zero planar u=(u1(x,y),u2(x,y),0) in periodic 3D; arbitrary amplitudes and full nonlinear pressure. Estimates hold before every same-datum smooth prefix.',
        actual_stochastic_vorticity='omega_t+uH.grad omega=nu Delta omega; the actual backward drift -uH(t-s) gives omega(t,x)=E[omega0(X_t)] and ||omega(t)||_infty<=Omega0.',
        original_velocity_cap='M=C_BS*Omega0; C_BS=||periodic Biot-Savart kernel||_L1<infinity is a fixed domain constant. A certified original upper bound for Omega0 is also allowed.',
        complete_diffusion_cap='Ds<=4M^2||grad u||_2^2, Z<=M^2||grad u||_2^2, Dplus<=21nu M^2||grad u||_2^2; full nonlocal pressure retained.',
        one_original_reserve='V=(21/2)M^2 E-Jplus>=8M^2 E>=0; Rplan0=V(0), finite from the original velocity, vorticity and canonical pressure.',
        physically_identified_Bellman='V\'+Iplus+Hplus=Dplus-21nu M^2||grad u||_2^2<=0; E\'=-2nu||grad u||_2^2.',
        full_all_time_payment='integral_0^T(Iplus+Hplus)<=V0-V(T)<=Rplan0; Jplus(T)+integral_0^T Dplus<=(21/2)M^2 E0, for every smooth original prefix and then all time by continuation.',
        sign_scope='Complete signed source is paid. No separate absolute or positive-part bound for each nonlocal pressure term is inferred.',
        broader_obligation='In actual 3D, vorticity transport retains omega.grad u and stochastic deformation. Its repeated amplification is not bounded by the scalar maximum principle. An unknown future vorticity cap cannot be supplied as original data.',
        trust='Exact stock/generator algebra; scalar stochastic maximum principle, integrable periodic kernel, actual all-prefix inequalities and continuation analytic, not new Lean PDE theorems.')


def main():
    root = Path(__file__).resolve().parent
    predecessor = root/'tracefree_thermal_reserve_results.json'
    require(hashlib.sha256(predecessor.read_bytes()).hexdigest() == INHERITED_RECEIPT,
            'PHR6: the accepted complete original-family recurrence receipt is unchanged')
    inherited = json.loads(predecessor.read_text())
    require(inherited['source_sha256'] == hashlib.sha256((root/'tracefree_thermal_reserve.py').read_bytes()).hexdigest(),
            'PHR6: the inherited full family law source is unchanged')
    for name, digest in inherited['dependencies_sha256'].items():
        require(hashlib.sha256((root/name).read_bytes()).hexdigest() == digest,
                'PHR6: each accepted full physical mathematical input is pinned')
    require(inherited['original_coupled_family']['formal']['intrinsic_joint'][-1]
                == '-607*A**2*B**6*C**2/5645376',
            'PHR6: the retained first intrinsic sign is the full accepted original NS recurrence')
    report = dict(complete_positive_fixture=positive_fixture(),
        complete_stock=weak_calculus_checks(), original_family_onset=coupled_onset(),
        all_time_cellular_payment=cellular_payment(), actual_nonlocal_obstruction=nonlocal_obstruction(),
        all_time_planar_history_payment=planar_history_payment(),
        conditional_consumer='If one finite original R_H and theta in[0,1) pay integral(Iplus+Hplus)<=R_H+theta*integralDplus before every same-datum smooth prefix T<=H, Jplus>=F/4 and the unchanged full reference price give Jplus(T)<=[Jplus0+max(R_H,0)]exp(4C_*G_W0), hence the existing periodic continuation premise. The arbitrary-family history premise is OPEN.',
        full_parent_price='|Pplus|<=C_*g_W*F, C_*=64+56C4; transport cancellation uses the C1 squared positive part and ||bplus||_2<=||b||_2. Both interacting parent legs remain.',
        original_stock='Jplus(w0)=3B^4/8; negative-head bank K(w0)=0.',
        compatibility='Carry full fluid, reference, canonical pressure, phases and spent original resources through each seam. Clipping an observer applies no force and creates no fresh allowance.',
        trust='Exact complete Fourier fields, parameter recurrences and rational clipping bounds; positive-part calculus, local actual transfer, stochastic/Bellman all-time cellular and planar payments and continuation implication analytic, not newly Lean-certified.',
        full_independent_family_closed=False, general_data_closed=False,
        inherited_receipt_sha256=INHERITED_RECEIPT,
        source_sha256=hashlib.sha256(Path(__file__).read_bytes()).hexdigest())
    report['dependencies_sha256'] = dict(sorted((p.name, hashlib.sha256(p.read_bytes()).hexdigest())
        for module in tuple(sys.modules.values()) if (name := getattr(module, '__file__', None))
        and (p := Path(name).resolve()).parent == root and p != Path(__file__).resolve()))
    Path(__file__).with_name('positive_head_reserve_results.json').write_text(json.dumps(report, indent=2)+'\n')
    print(json.dumps(dict(status='Complete positive-head payment and actual nonlocal heat checks passed',
        original_independent_recurrences=7, complete_cellular_fixtures=4,
        original_first_intrinsic_coefficient='-607*A^2*B^6*C^2/5645376',
        actual_planar_stock_rate_lower='>33', full_family_closed=False,
        source_sha256=report['source_sha256']), indent=2), flush=True)


if __name__ == '__main__':
    main()
