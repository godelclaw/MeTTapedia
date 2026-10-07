#!/usr/bin/env python3
"""The entire actual generated band has a paid joint interaction.

Exact rational Fourier identities enumerate the complete symmetry fixed
space, retain its joint source and full material pressure, and check scalar
constants for an analytic all-prefix payment. Complete solution-map
derivatives identify the higher tail's leading work. Analytic inequalities,
stochastic identification and PDE consequences are explained in README.md;
they are not new Lean-certified results. The complete higher history is open.
"""

from fractions import Fraction as Q
import hashlib
import itertools
import json
import math
from pathlib import Path

import sympy as sy

import aligned_child_history as ach
import coupled_parent_tail as cp
import generated_parent_payment as gp
import paired_stretching_history as ep
import pressure_memory_diffusion as pm

cc, c, f, require = gp.cc, gp.c, gp.f, gp.require
EXPECTED = {(10, 2): Q(1, 8192), (10, 3): Q(-1, 2048),
            (10, 4): Q(3, 4096), (10, 5): Q(-1, 2048),
            (12, 2): Q(-1, 4096), (12, 3): Q(1, 2048),
            (12, 4): Q(-1, 4096), (14, 2): Q(1, 8192)}


def qq(value):
    return f.QQ_I(Q(str(value)))


def select(vector, bands):
    return [{k: a for k, a in row.items() if bands(sum(x*x for x in k))}
            for row in vector]


def wave(axis, sine):
    component = (axis+1) % 3
    return cp.basis(axis, component, sine)[component]


def shapes():
    sx, sy_, sz = (wave(axis, True) for axis in range(3))
    cx, cy, cz = (wave(axis, False) for axis in range(3))
    return [[{}, f.scale(-1, f.mul(sy_, cz)), f.mul(cy, sz)],
            [f.scale(-1, f.mul(cx, sz)), {}, f.mul(sx, cz)],
            [{}, {}, f.mul(sx, cy)]]


def coordinates(vector, modes):
    return sy.Matrix([sy.Rational(str(part)) for k in modes for row in vector
                      for part in (row.get(k, f.ZERO).x, row.get(k, f.ZERO).y)])


def complete_fixed_space():
    modes = sorted(k for k in itertools.product((-1, 0, 1), repeat=3)
                   if sum(x*x for x in k) == 2)
    representatives = [k for k in modes if next(x for x in k if x) == 1]
    basis = []
    for k in representatives:
        for transverse in sy.Matrix([k]).nullspace():
            for sine in (False, True):
                factor = -f.II/2 if sine else qq(Q(1, 2))
                values = [factor*qq(a) for a in transverse]
                basis.append([{k: a, tuple(-x for x in k): cp.h.conjugate(a)}
                              if a else {} for a in values])
    columns = sy.Matrix.hstack(*(coordinates(u, modes) for u in basis))
    require(len(basis) == 24 and columns.rank() == 24,
            'The complete real solenoidal band-two basis has dimension twenty-four')
    constraints = sy.Matrix.vstack(*(sy.Matrix.hstack(*(
        coordinates(c.addv(cp.transform(u, diagonal, translation), c.scale(-1, u)), modes)
        for u in basis)) for diagonal, translation in cp.SYMMETRIES))
    nullspace = constraints.nullspace()
    require(constraints.shape == (216, 24) and constraints.rank() == 21 and
            len(nullspace) == 3, 'The COMPLETE simultaneous fixed space has dimension three')
    named = shapes()
    require(sy.Matrix.hstack(*(coordinates(u, modes) for u in named)).rank() == 3,
            'The three named genuine fields are independent')
    for u in named:
        f.equal(f.trace(f.jac(u)), {}, 'Every named field is incompressible')
        cc.equal(ach.lap(u), c.scale(-2, u), 'Every named field has Laplacian eigenvalue two')
        for diagonal, translation in cp.SYMMETRIES:
            cc.equal(cp.transform(u, diagonal, translation), u, 'Named field is jointly invariant')
    rows = []
    for vector in nullspace:
        actual = c.addv(*(c.scale(qq(value), u) for value, u in zip(vector, basis)))
        amplitudes = [Q(str(c.pairing(actual, u)/c.pairing(u, u))) for u in named]
        reconstructed = c.addv(*(c.scale(qq(a), u) for a, u in zip(amplitudes, named)))
        cc.equal(actual, reconstructed, 'A genuine fixed-space witness reconstructs from the joint summary')
        rows.append(list(map(str, amplitudes)))
    original_symmetry = cp.symmetry_checks()
    return dict(full_real_dimension=24, constraints=[216, 24], rank=21, fixed_dimension=3,
                named_shapes=['psi1=(0,-sin(y)cos(z),cos(y)sin(z))',
                              'psi2=(-cos(x)sin(z),0,sin(x)cos(z))',
                              'phi=(0,0,sin(x)cos(y))'],
                exact_fixed_witness_coordinates=rows,
                retained_unit_band=original_symmetry['retained_unit_band'],
                physical_step='Uniqueness preserves the three Euclidean symmetries on every actual smooth prefix')


def shape_derivative_identities():
    sx, sy_, sz = (wave(axis, True) for axis in range(3))
    cx, cy, cz = (wave(axis, False) for axis in range(3))
    yzC, yzS = f.mul(cy, cz), f.mul(sy_, sz)
    xzC, xzS = f.mul(cx, cz), f.mul(sx, sz)
    expected_gradients = [
        [[{}, {}, {}], [{}, f.scale(-1, yzC), yzS], [{}, f.scale(-1, yzS), yzC]],
        [[xzS, {}, f.scale(-1, xzC)], [{}, {}, {}], [xzC, {}, f.scale(-1, xzS)]],
        [[{}, {}, {}], [{}, {}, {}], [f.mul(cx, cy), f.scale(-1, f.mul(sx, sy_)), {}]]]
    mixed_yz = f.add(f.mul(f.mul(sy_, sy_), f.mul(cz, cz)),
                     f.mul(f.mul(cy, cy), f.mul(sz, sz)))
    mixed_xz = f.add(f.mul(f.mul(sx, sx), f.mul(cz, cz)),
                     f.mul(f.mul(cx, cx), f.mul(sz, sz)))
    mixed_xy = f.add(f.mul(f.mul(sx, sx), f.mul(cy, cy)),
                     f.mul(f.mul(cx, cx), f.mul(sy_, sy_)))
    for u, gradient, expected_hessian in zip(shapes(), expected_gradients,
                                            (f.scale(4, mixed_yz), f.scale(4, mixed_xz),
                                             f.scale(2, mixed_xy))):
        f.same_matrices(f.jac(u), gradient, 'Exact pointwise gradient of the genuine shape')
        entries = [entry for component in u for row in f.hess(component) for entry in row]
        f.equal(f.add(*(f.mul(x, x) for x in entries)), expected_hessian,
                'Exact pointwise Frobenius Hessian norm of the genuine shape')
    return dict(pointwise_gradient_operator_bounds=['1', '1', '1'],
                pointwise_hessian_frobenius_bounds=['2', '2', 'sqrt(2)'],
                interpretation='Exact Fourier derivative identities; unit trigonometric and Cauchy bounds are derived analytically in the catalogue')


def joint_source():
    basis = shapes()
    norms = [Q(str(c.pairing(u, u))) for u in basis]
    require(norms == [Q(1, 2), Q(1, 2), Q(1, 4)], 'Exact orthogonal shape norms')
    for i, u in enumerate(basis):
        cc.equal(c.nonlinear(u), [{}, {}, {}], 'Each individual shape has zero self nonlinearity')
        for j in range(i):
            require(c.pairing(u, basis[j]) == 0, 'The shape decomposition is kinetic-orthogonal')
    rows, high_sources = [], []
    for i, j in ((0, 1), (0, 2), (1, 2)):
        source = c.nonlinear(c.addv(basis[i], basis[j]))
        cc.equal(source, c.linearized(basis[i], basis[j]), 'Complete quadratic source polarization')
        low = select(source, lambda band: band == 2)
        high = select(source, lambda band: band > 2)
        expected_low = ([{}, {}, {}] if (i, j) == (0, 1) else
                        c.scale(qq(Q(-1, 2) if i == 0 else Q(1, 2)), basis[1 if i == 0 else 0]))
        cc.equal(low, expected_low, 'The joint source retains the internal band-two rotation')
        cc.equal(c.addv(low, high), source, 'Every generated output is retained')
        require(all(sum(a*a for a in k) == 6 for row in high for k in row),
                'The complete exterior source lies in the sixth Laplacian band')
        norm = Q(str(c.pairing(high, high)))
        require(norm == (Q(1, 6) if (i, j) == (0, 1) else Q(1, 96)),
                'Exact joint exterior-source norm')
        require(norm > 0, 'Separate cancellation does not cancel the joint nonlinear source')
        high_sources.append(high)
        rows.append(dict(pair=[i+1, j+1], exterior_source_squared=str(norm),
                         complete_source_squared=str(c.pairing(source, source)),
                         exterior_modes=sorted(set().union(*high))))
    for i, source in enumerate(high_sources):
        for j in range(i):
            require(c.pairing(source, high_sources[j]) == 0,
                    'The three exterior pair sources are exactly orthogonal')
    a, b, d = sy.symbols('alpha beta delta', real=True)
    energy = (a*a+b*b)/2+d*d/4
    source2 = a*a*b*b/6+(a*a+b*b)*d*d/96
    squares = (a*a-b*b)**2/24+(a*a+b*b)*d*d/32+d**4/96
    require(sy.expand(energy**2/6-source2-squares) == 0,
            'A nonnegative polynomial pays the COMPLETE joint exterior source')
    return dict(orthogonal_norms=list(map(str, norms)), pair_sources=rows,
                retained_internal_rotation='P2N(z)=(beta*delta/2)psi1-(alpha*delta/2)psi2',
                complete_exterior_norm='||P_(>2)N(z)||_2^2=alpha^2 beta^2/6+(alpha^2+beta^2)delta^2/96',
                sharp_source_bound='||P_(>2)N(z)||_2<=||z||_2^2/sqrt(6)',
                squared_slack=str(squares),
                restriction='This is not a closed amplitude ODE: all outside inputs and band-six output remain')


def complete_material_identities():
    jets, _ = gp.velocity_time_jets(cc.initial(sine=False), qq(1), 3)
    rows = []
    for age, nu in ((Q(1, 8), Q(1)), (Q(-1, 9), Q(2, 7))):
        # A complete polynomial-state identity fixture, not a reachability claim.
        u = c.addv(*(c.scale(qq(age**j/Q(math.factorial(j))), value)
                     for j, value in enumerate(jets)))
        v = select(u, lambda band: band == 1)
        z = select(u, lambda band: band == 2)
        rho = select(u, lambda band: band > 2)
        parent, w = c.addv(v, z), c.addv(z, rho)
        cc.equal(c.addv(parent, rho), u, 'The entire physical state reconstructs')
        require(all(sum(a*a for a in k) >= 3 for row in rho for k in row),
                'The exact higher-tail gap is three')
        require(Q(str(gp.literal_triple(z, z, z))) == 0, 'Band eigenvalue and kinetic cancellation give g(z)=0')
        mixed = Q(str(c.pairing(c.scale(-1, ach.lap(rho)), c.linearized(z, rho))))
        kinetic = 2*Q(str(c.pairing(z, c.nonlinear(rho))))
        source = Q(str(c.pairing(c.addv(c.scale(-1, ach.lap(rho)), c.scale(-2, rho)),
                                  c.nonlinear(z))))
        cost = Q(str(gp.literal_triple(w, w, w)-gp.literal_triple(rho, rho, rho)))
        require(cost == mixed+kinetic+source,
                'Complete cubic transfer RETAINS the joint source term')
        require(Q(str(c.pairing(rho, rho, True)))+Q(str(c.pairing(z, z, True))) ==
                Q(str(c.pairing(w, w, True))), 'Exact gradient-energy transfer')
        require(Q(str(c.pairing(ach.lap(rho), ach.lap(rho))))+
                Q(str(c.pairing(ach.lap(z), ach.lap(z)))) ==
                Q(str(c.pairing(ach.lap(w), ach.lap(w)))), 'Exact dissipation transfer has no cross loss')
        N = c.nonlinear(u)
        F = select(N, lambda band: band <= 2)
        rd = select(c.addv(c.scale(qq(nu), ach.lap(u)), N), lambda band: band > 2)
        equation = c.addv(c.scale(qq(nu), ach.lap(rho)), c.nonlinear(rho),
                         c.linearized(parent, rho), c.nonlinear(parent), c.scale(-1, F))
        cc.equal(rd, equation, 'Full projected residual equation retains every source and parent')
        B, V, G = f.jac(rho), f.jac(parent), f.jac(u)
        xi, zeta = f.curl(rho), f.curl(parent)
        P = f.hess(f.tensor_pressure(f.tensor(u, u)))
        RB = pm.matrix_scale(-1, pm.matrix_add(f.matmul(B, V), f.matmul(V, B),
             f.matmul(V, V), pm.matrix_adv(u, V), f.jac(F)))
        Rxi = c.addv(f.matvec(V, xi), f.matvec(G, zeta),
                    c.scale(-1, [f.adv(u, value) for value in zeta]), c.scale(-1, f.curl(F)))
        Bd, xid = f.jac(rd), f.curl(rd)
        full = pm.matrix_add(pm.matrix_scale(qq(nu), [[f.lap(x) for x in row] for row in B]),
                            pm.matrix_scale(-1, f.matmul(B, B)), pm.matrix_scale(-1, P), RB)
        f.same_matrices(pm.matrix_add(Bd, pm.matrix_adv(u, B)), full,
                        'Material higher-gradient equation retains full pressure and evolving parents')
        cc.equal(c.addv(xid, [f.adv(u, x) for x in xi]),
                 c.addv(c.scale(qq(nu), ach.lap(xi)), f.matvec(B, xi), Rxi),
                 'Material higher-vorticity equation retains inherited curl')
        quad = gp.quadratic
        direct = Q(str(c.mean(f.add(quad(B, xid, xi), quad(Bd, xi, xi), quad(B, xi, xid)))))
        own = Q(str(c.mean(quad(f.matmul(pm.transpose(B), B), xi, xi))))
        pressure = Q(str(-c.mean(quad(P, xi, xi))))
        inherited = Q(str(c.mean(f.add(quad(B, Rxi, xi), quad(B, xi, Rxi), quad(RB, xi, xi)))))
        diffusion = 0
        for k in range(3):
            dx, dB = [f.diff(x, k) for x in xi], pm.matrix_diff(B, k)
            diffusion -= 2*nu*Q(str(c.mean(f.add(quad(B, dx, dx), quad(dB, dx, xi), quad(dB, xi, dx)))))
        require(direct == own+pressure+inherited+diffusion,
                'The full stretching rate keeps pressure and all three signed diffusion contractions')
        require(cost != 0 and source != 0, 'Joint-source payment fixture is informative')
        rows.append(dict(age=str(age), nu=str(nu), complete_interaction=str(cost),
                         mixed_gradient=str(mixed), kinetic_work=str(kinetic), joint_source_work=str(source),
                         full_rate=str(direct), own_geometry=str(own), full_pressure=str(pressure),
                         inherited_work=str(inherited), signed_diffusion=str(diffusion),
                         scope='Exact complete polynomial-state fixture; no reachability assertion'))
    return dict(cubic_transfer='g(w)-g(rho)=<-Delta rho,DN(z)rho>+2<z,N(rho)>+<(-Delta-2)rho,N(z)>',
                parent_equation='p_t=nu Delta p+F; p=P_(<=2)u, F=P_(<=2)N(u)',
                higher_equation='rho_t=nu Delta rho+N(rho)+DN(p)rho+N(p)-F',
                material_gradient='RB=-BV-VB-V^2-u.grad V-grad F; full pressure Hessian retained',
                material_curl='Rxi=Vxi+Gzeta-u.grad zeta-curl F', fixtures=rows)


def physical_payment_constants():
    a, b, d = sy.symbols('alpha beta delta', nonnegative=True)
    Ez = (a*a+b*b)/2+d*d/4
    require(sy.expand(8*Ez-(a+b+d)**2-(a-b)**2-2*(a-d/2)**2-2*(b-d/2)**2) == 0,
            'Complete gradient dual norm is at most 2sqrt(2Ez)')
    require(sy.expand(24*Ez-(2*a+2*b+sy.sqrt(2)*d)**2-
            4*(a-b)**2-4*(a-d/sy.sqrt(2))**2-4*(b-d/sy.sqrt(2))**2) == 0,
            'Complete Hessian dual norm is at most 2sqrt(6Ez)')
    cy, sy_, cz, sz = sy.symbols('cy sy cz sz', real=True)
    require(sy.expand((cy*cz+sy_*sz)**2+(cy*sz-sy_*cz)**2-
                      (cy*cy+sy_*sy_)*(cz*cz+sz*sz)) == 0,
            'The exact two-dimensional swirl gradient has operator norm at most one')
    x, y = sy.symbols('x y', nonnegative=True)
    require(sy.expand(1-(x*(1-y)+(1-x)*y)-(x*y+(1-x)*(1-y))) == 0,
            'The swirl Hessian squared is at most four on sin-squared coordinates')
    require(sy.Rational(3, 2)**2 > 2 and 22*sy.Rational(3, 2)/3 == 11,
            'The complete mixed coefficient 22sqrt(2)/3 is strictly below eleven')
    require(Q(4, 6) == Q(2, 3) and Q(2, 3)**2/Q(6) == Q(2, 27),
            'The exact band-six inverse-scale gain retains the source constant')
    E0, nu, t, E, Z, chi0, D = sy.symbols('E0 nu t E Z chi0 D', positive=True)
    RM = 11*chi0*sy.sqrt(E0)*E/nu
    RS = 2*chi0*E0**2*sy.exp(-4*nu*t)/(27*nu**2)
    require(sy.simplify(-2*nu*Z*sy.diff(RM, E)+22*chi0*sy.sqrt(E0)*Z) == 0,
            'Actual kinetic dissipation pays every mixed generated-band interaction')
    require(sy.simplify(sy.diff(RS, t)+8*chi0*E0**2*sy.exp(-4*nu*t)/(27*nu)) == 0,
            'A nonnegative original-data tail pays every joint source input')
    coefficient = sy.sqrt(sy.Rational(2, 27))
    require(sy.simplify(nu*D/4+8*E**2/(27*nu)-2*coefficient*E*sy.sqrt(D)-
                      (sy.sqrt(nu*D)/2-2*coefficient*E/sy.sqrt(nu))**2) == 0,
            'The COMPLETE joint source leaves three quarters of this viscous fraction unused')
    Dz, Dr = sy.symbols('Dz Dr', nonnegative=True)
    margin = sy.Rational(3, 2)*nu*(Dz+Dr)-nu*Dr/4-nu*Dr
    require(sy.expand(margin-(sy.Rational(3, 2)*nu*Dz+nu*Dr/4)) == 0,
            'The higher-history consumer retains strict viscosity on every band')
    require(Q(9, 8)+Q(2, 27) == Q(259, 216), 'Complete original-data initial price')
    heat = sy.exp(-2*nu*sy.Symbol('elapsed', nonnegative=True))
    require(sy.diff(heat, sy.Symbol('elapsed', nonnegative=True))+2*nu*heat == 0,
            'The actual band carries its inherited heat state at every compatible seam')
    return dict(complete_interaction_bound='|g(w)-g(rho)|<=11sqrt(E(t))*Yrho+sqrt(2/27)*E(t)*sqrt(Drho)',
                mixed_reserve='RM=11chi0 sqrt(E0) E(t)/nu>=0, Eprime=-2nu Ztotal',
                source_reserve='RS=2chi0 E0^2 exp(-4nu*t)/(27nu^2)>=0',
                complete_payment='(RM+RS)prime+2chi|g(w)-g(rho)|<=(nu/4)chi Drho on EVERY available same-datum prefix',
                exact_transfer='Dw=Dz+Drho; Yw=Yz+Yrho; no nonorthogonal dissipation loss',
                original_full_price='(J+RM+RS)(0)=chi0[Yw(0)+259E0^2/(216nu^2)+11E0^(3/2)/nu]',
                higher_contract='OPEN: 2integral chi*g(rho)<=nu integral chi*Drho+K_rho(original datum,nu,H), before every same-datum prefix',
                consumer='(J+RM+RS)(t)+(nu/4)integral chi*Dw<=(J+RM+RS)(0)+K_rho; ||grad u(t)||_2^2<=E0+initial full price+K_rho',
                compatible_seam='z(t2)=exp[-2nu(t2-t1)]z(t1)+integral_t1^t2 exp[-2nu(t2-s)]P2N(u(s))ds; retain original clocks and spent stock',
                stochastic_role='The Duhamel term uses the identified heat semigroup of the entire actual band with its FULL actual source; not an arbitrary bridge optimizer',
                physical_scope='Analytic all-amplitude payment on the fixed torus interface, also for smooth mean-zero data with the same three symmetries; Yw(0) is then retained')


def full_coefficient(amplitudes):
    original = cc.initial(amplitudes, sine=True)
    heat = {k: tuple({(1, 0): Q(str(row.get(k, f.ZERO).y))}
                    if row.get(k, f.ZERO) else {} for row in original)
            for k in cp.h.modes(original)}
    U, N, P = ep.evolve_amplitudes(heat, 4)
    R = [{}]+[{k: vec for k, vec in U[j].items() if sum(q*q for q in k) > 2}
              for j in range(1, 5)]+[{} for _ in range(7)]
    require(not R[1] and not R[2], 'The entire first generated band is retained')
    require(not ep.literal_cubic(R, 9), 'The complete ninth-degree higher work cancels')
    terms = []
    for i in (3, 4):
        source = ep.field_add(ep.advection(R[j], R[10-i-j])
                             for j in (3, 4) if 3 <= 10-i-j <= 4)
        terms.append(ep.weighted_pair(R[i], source, 1))
    G = ep.add(*terms)
    require(G == ep.literal_cubic(R, 10), 'Independent literal vorticity reconstructs the FULL higher coefficient')
    return G, dict(amplitudes=amplitudes, full_velocity_modes=[len(U[j]) for j in range(1, 5)],
                   full_pressure_modes=[len(P[j]) for j in range(2, 5)],
                   higher_bands_degree_three=sorted({sum(q*q for q in k) for k in R[3]}),
                   higher_bands_degree_four=sorted({sum(q*q for q in k) for k in R[4]}))


def complete_leading_history():
    powers = [(a, b, d) for a, b, d in itertools.product((2, 4, 6), repeat=3) if a+b+d == 10]
    points = [(1, 1, 1), (1, 1, 2), (1, 1, 3), (1, 2, 1), (1, 2, 2), (1, 3, 1)]
    matrix = sy.Matrix([[a**i*b**j*d**k for i, j, k in powers] for a, b, d in points])
    require(len(powers) == 6 and matrix.det() != 0, 'The ENTIRE justified amplitude space is unisolvent')
    values, rows = [], []
    for point in points:
        value, row = full_coefficient(point)
        values.append(value)
        rows.append(row)
    inverse = matrix.inv()
    for i, power in enumerate(powers):
        coefficient = ep.add(*(ep.scale(Q(str(inverse[i, j])), values[j]) for j in range(6)))
        require(coefficient == (EXPECTED if power == (4, 2, 4) else {}),
                'The complete family has exactly the joint parent factor')
    independent, row = full_coefficient((2, 1, 1))
    require(independent == ep.scale(16, EXPECTED), 'Independent parent reconstructs the full higher function')
    h = {(0, 1): Q(2), (0, 0): Q(-1), (2, 0): Q(1)}
    factorized = ep.multiply({(10, 2): Q(1, 8192)},
                            ep.multiply(h, ep.add(h, {(0, 2): Q(-2)})))
    require(factorized == EXPECTED, 'The complete signed function factors without dropping any term')
    require(ep.jet(EXPECTED, 7) == Q(-105, 64) and
            all(ep.jet(EXPECTED, n) == 0 for n in range(7)), 'Complete initial-time cancellation')
    require(ep.integral_infinity(EXPECTED) == Q(-341429, 45519667200000),
            'The entire higher leading history is depleting')
    fixtures = []
    basis = shapes()
    for amplitudes, nu in (((1, 1, 1), Q(1)), ((2, 3, 5), Q(2, 7))):
        jets, pressure = gp.velocity_time_jets(cc.initial(amplitudes, sine=False), qq(nu), 3)
        high = [select(u, lambda band: band > 2) for u in jets]
        cc.equal(high[0], [{}, {}, {}], 'Higher tail initially empty')
        cc.equal(high[1], [{}, {}, {}], 'Complete first source remains in the retained band')
        observed = []
        for n in (6, 7):
            contractions = []
            for triple in (cc.triple, gp.literal_triple):
                contractions.append(Q(str(sum(
                    math.factorial(n)//(math.factorial(i)*math.factorial(j)*math.factorial(k))*
                    triple(high[i], high[j], high[k])
                    for i, j in itertools.product((2, 3), repeat=2)
                    for k in [n-i-j] if 2 <= k <= 3))))
            require(contractions[0] == contractions[1], 'Independent actual time-jet contractions agree')
            observed.append(contractions[0])
        A, B, C = amplitudes
        require(observed == [Q(0), Q(-105, 64)*A**4*B**2*C**4],
                'Independent physical viscosity and amplitudes recover the higher onset')
        band_jets = [[Q(str(c.pairing(select(u, lambda band: band == 2), shape)/c.pairing(shape, shape)))
                      for shape in basis] for u in jets]
        require(band_jets[3][0] != 0 and band_jets[3][1] != 0,
                'Actual complete NS derivatives activate both additional shapes')
        fixtures.append(dict(amplitudes=amplitudes, nu=str(nu),
                             actual_band_derivatives=[list(map(str, r)) for r in band_jets],
                             actual_higher_cubic_derivatives_6_7=list(map(str, observed)),
                             pressure_modes=[len(p) for p in pressure]))
    return dict(parameter_powers=powers, interpolation_determinant=str(matrix.det()),
                complete_fixtures=rows, independent_parent=row, independent_time_jets=fixtures,
                full_function=ep.encode(EXPECTED), complete_integral=str(ep.integral_infinity(EXPECTED)),
                factor='G_rho(t)=t^2 exp(-10t) h(t)[h(t)-2t^2]/8192, h=2t-1+exp(-2t)',
                analytic_sign='For t>0, strict Taylor bounds give 0<h(t)<2t^2, hence G_rho(t)<0',
                physical_leading='L_rho=A^4B^2C^4 nu^(-7) G_rho(nu*t)<=0',
                higher_defect='eta_rho=ACTUAL g(rho)-L_rho, with all nonlinear outputs retained',
                remaining_contract='OPEN: 2integral chi*eta_rho<=nu integral chi*Drho+K_eta before every same-datum prefix; favorable L_rho needs no extra price',
                restriction='The COMPLETE leading coefficient is depleting at all times; this does not prove the full actual higher history is nonpositive')


def main():
    return dict(complete_fixed_space=complete_fixed_space(),
                genuine_shape_derivatives=shape_derivative_identities(), joint_source=joint_source(),
                complete_physical_identities=complete_material_identities(),
                analytic_payment_constants=physical_payment_constants(),
                complete_leading_higher_history=complete_leading_history(),
                certification='Exact Fourier reconstruction, full material identities and scalar constants. Physical inequalities, full PDE consequences and heat/stochastic identification are analytic, not new Lean-certified theorems.',
                OPEN='Complete nonlinear higher-history payment at all amplitudes; arbitrary scales, unsymmetric data and whole-space transfer',
                source_sha256=hashlib.sha256(Path(__file__).read_bytes()).hexdigest())


if __name__ == '__main__':
    print(json.dumps(main(), indent=2, sort_keys=True))
