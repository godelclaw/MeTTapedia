#!/usr/bin/env python3
"""Complete thermal payment and actual coupled-family nonlinear recharge.

Trace-free pressure estimates give a nonnegative thermal reserve for full
three-dimensional fields. The original coupled NS histories recharge it
at their first intrinsic return. Exact full-field and parameter checks
support the analytic estimates; no all-horizon or new Lean claim is made.
"""
from fractions import Fraction as Q
from math import factorial
import hashlib
import json
from pathlib import Path
import sys

import sympy as sym
import bernoulli_source_evolution as se
import cellular_thermal_reserve as ctr

f, br, rc, old = ctr.f, ctr.br, ctr.rc, ctr.old
require = ctr.require
DELTA = Q(5, 2)


def pair(a, b):
    return br.rational(ctr.pc.scalar_pair(a, b))


def inner(a, b):
    return sum(pair(x, y) for x, y in zip(a, b))


def tracefree(w):
    s = f.dot(w, w)
    return [[f.add(f.mul(w[i], w[j]), f.scale(Q(-1, 3), s) if i == j else {})
             for j in range(3)] for i in range(3)]


def symbolic_checks():
    w = sym.symbols('w0:3', real=True)
    v = sym.symbols('v0:3', real=True)
    k = sym.symbols('k0:3', real=True)
    s, v2 = sum(x*x for x in w), sum(x*x for x in v)
    dot, k2 = sum(x*y for x, y in zip(w, v)), sum(x*x for x in k)
    matrix = sym.Matrix(3, 3, lambda i, j: w[i]*w[j]-(s/3 if i == j else 0))
    derivative = sym.Matrix(3, 3, lambda i, j: w[i]*v[j]+v[i]*w[j]
                            -(2*dot/3 if i == j else 0))
    multiplier = sym.Matrix(3, 3, lambda i, j: k[i]*k[j]/k2
                            -(sym.Rational(1, 3) if i == j else 0))
    norm = lambda m: sum(x*x for x in m)
    require(sym.expand(norm(matrix)-2*s*s/3) == 0
            and sym.expand(norm(derivative)-2*s*v2-2*dot*dot/3) == 0,
            'TTR1: complete pointwise trace-free tensor and derivative identities')
    require(sym.factor(norm(multiplier)-sym.Rational(2, 3)) == 0,
            'TTR1: the pressure multiplier has norm squared two-thirds on trace-free tensors')
    a, x = sym.symbols('a x', nonnegative=True)
    upper = (a*a-x*x)/4+(2*a/3+x/6)**2
    require(sym.expand(3*a*a/4-upper-2*(x-a/2)**2/9) == 0,
            'TTR1: the periodic mean correction retains a nonnegative square remainder')
    h, j = sym.symbols('h j', real=True)
    require(sym.expand(sym.Rational(9, 8)*h*h+9*j*j-(h+j)**2
                       -(h-8*j)**2/8) == 0,
            'TTR2: weighted Young pays both complete Bernoulli gradient terms')
    Ds, Z, B, nu = sym.symbols('Ds Z B nu', nonnegative=True)
    D = nu*(Ds/2+Z+6*B)
    cap = 3*Z/2+3*Ds/8
    thermal = sym.Rational(5, 2)*nu*(2*Ds+4*Z)-D
    require(sym.expand(thermal-9*nu*Ds/4-6*nu*(cap-B)) == 0,
            'TTR2: the complete diffusion cap gives the retained thermal margin')
    return dict(tensor_norm='2*s^2/3', derivative_norm='2*s*|v|^2+2*(w.v)^2/3',
        tracefree_multiplier_norm_squared='2/3', periodic_bernoulli_cap='3*F/4',
        whole_space_bernoulli_cap='25*F/36',
        gradient_cap='3*Z/2+3*Ds/8', thermal_margin='9*nu*Ds/4')


def physical_fixture(name, w, U, nu):
    for field in (w, U):
        f.equal(rc.divergence(field), {}, 'TTR3: complete physical fields are solenoidal')
    s, p = f.dot(w, w), old.pressure(w)
    b = f.add(p, f.scale(Q(1, 2), s))
    F, B, mu = pair(s, s), pair(b, b), br.rational(s.get(f.ORIGIN, f.ZERO))
    M = tracefree(w)
    f.equal(f.trace(M), {}, 'TTR1: full Fourier tensor is pointwise trace-free')
    corrected = f.add(f.tensor_pressure(M), f.scale(Q(1, 6), s),
                      {f.ORIGIN: f.QQ_I(mu/3)})
    f.equal(b, corrected, 'TTR1: pressure preserves the exact periodic mean correction')
    mnorm = sum(pair(row, row) for rows in M for row in rows)
    tnorm = pair(f.tensor_pressure(M), f.tensor_pressure(M))
    Ds = inner(f.grad(s), f.grad(s))
    rho = f.add(*(f.mul(a, a) for rows in f.jac(w) for a in rows))
    Z, gradb = pair(s, rho), inner(f.grad(b), f.grad(b))
    gradM = sum(pair(f.diff(row, j), f.diff(row, j))
                for rows in M for row in rows for j in range(3))
    require(mnorm == 2*F/3 and gradM == 2*Z+Ds/6
            and tnorm <= 2*mnorm/3 and B <= 3*F/4
            and gradb <= 3*Z/2+3*Ds/8,
            'TTR1--TTR2: exact complete field norms meet every analytic cap')
    J = F/4+3*B
    R = DELTA*F-J
    D = nu*(Ds/2+Z+6*gradb)
    heat = [f.scale(nu, f.lap(a)) for a in w]
    N, L = rc.bilinear(w, w), rc.linear(U, w)
    full = se.Series.vsum(heat, N, L)
    rc.equal_vectors(full, se.Series.vsum(old.rhs(se.Series.vsum(U, w), nu),
                         se.Series.vscale(-1, old.rhs(U, nu))),
                     'TTR3: both full parent legs reconstruct the actual unforced relative equation')
    receiver = ctr.bh.gradient(w)

    def variations(e):
        ws = f.dot(w, e)
        dF = 4*pair(s, ws)
        dp = se.sp.old.pressure_cross(w, e)
        dJ = dF/4+6*pair(b, f.add(dp, ws))
        require(dJ == inner(receiver, e),
                'TTR3: independent full adjoint and pressure-leg stock variations agree')
        return dF, dJ, DELTA*dF-dJ

    hF, hJ, hR = variations(heat)
    nF, I, nR = variations(N)
    lF, lJ, lR = variations(L)
    fullF, fullJ, fullR = variations(full)
    Qwork = pair(p, f.adv(w, s))
    H, C = hJ+D, -DELTA*hF-D
    require(R >= 0 and hF == -nu*(2*Ds+4*Z)
            and nF == 4*Qwork and nR == 10*Qwork-I
            and hR+H == -C and C >= 9*nu*Ds/4
            and fullR+I+H == 10*Qwork-C+lR
            and fullF == hF+nF+lF and fullJ == hJ+I+lJ,
            'TTR3: complete thermal payment retains intrinsic and shared-parent recharge')
    if name == 'full_3D':
        forcing = se.Series.vscale(Q(2, 7), f.fixture())
        fF, _, fR = variations(forcing)
        forcedF, _, forcedR = variations(se.Series.vsum(full, forcing))
        require(forcedR+I+H == 10*Qwork-C+lR+fR
                and forcedF == fullF+fF,
                'TTR3: forcing adds its full reserve and velocity-moment work; thermal payment alone cannot exclude it')
    return dict(name=name, nu=str(nu), F=str(F), bernoulli_squared=str(B),
        J=str(J), nonnegative_thermal_reserve=str(R), complete_diffusion=str(D),
        complete_heat=str(H), retained_thermal_margin=str(C),
        intrinsic_pressure_work=str(Qwork), intrinsic_joint=str(I),
        intrinsic_reserve_recharge=str(nR), complete_parent_reserve_rate=str(lR),
        actual_reserve_rate=str(fullR), actual_joint_rate=str(fullJ),
        input_modes=len(set().union(*w)), full_tangent_modes=len(set().union(*full)))


def family_rows(w, convert):
    ser = se.Series(5)
    s, p, N = ser.dot(w, w), ser.pressure(w, w), ser.bilinear(w, w)
    dF = ser.combine((4, ser.pair(s, ser.dot(w, N))))
    I = ser.variation(w, N)
    recharge = ser.combine((f.QQ_I(DELTA), dF), (-1, I))
    adv_s = [f.add(*(f.adv(w[i], s[n-i]) for i in range(n+1))) for n in range(6)]
    Qwork = ser.pair(p, adv_s)
    require(all(a == 4*b for a, b in zip(dF, Qwork)),
            'TTR4: independent canonical pressure work agrees with full intrinsic quartic variation')
    # All fields are solenoidal; derivatives retain every generated output.
    require(all(not rc.divergence(v) for v in w),
            'TTR4: all complete reached coefficient fields remain solenoidal')
    return {name: list(map(convert, row)) for name, row in
            [('quartic_pressure_work', Qwork), ('intrinsic_joint', I),
             ('intrinsic_reserve_recharge', recharge)]}


def family_checks():
    ring = f.QQ_I.poly_ring('A', 'B', 'C', 'nu')
    A, B, C, nu = ring.gens
    reference = se.Series.vsum(se.Series.vscale(A, old.original(1, 0, 0)),
                              se.Series.vscale(C, old.original(0, 0, 1)))
    initial = se.Series.vsum(reference, se.Series.vscale(B, old.original(0, 1, 0)))
    u, U = old.coefficient_jets(initial, nu, 5), old.coefficient_jets(reference, nu, 5)
    w = [se.Series.vsum(a, se.Series.vscale(-1, b)) for a, b in zip(u, U)]
    convert = lambda value: sym.factor(ring.to_sympy(ring.convert(value)))
    rows = family_rows(w, convert)
    a, b, c, snu = map(ring.to_sympy, ring.gens)
    amplitude = a*a*b**6*c*c
    coefficients = dict(quartic_pressure_work=Q(7, 85536),
                        intrinsic_joint=Q(-607, 5645376),
                        intrinsic_reserve_recharge=Q(5227, 5645376))
    for name, row in rows.items():
        expected = [0]*5+[sym.Rational(coefficients[name].numerator,
                                      coefficients[name].denominator)*amplitude]
        require(all(sym.expand(x-y) == 0 for x, y in zip(row, expected)),
                'TTR4: independent finite amplitudes and viscosity satisfy the complete '+name+' law')
    fixtures = []
    for amps, viscosity in [((1, 1, 1), Q(1, 500)), ((3, 1, 1), Q(1, 5000)),
            ((2, -1, 3), Q(2, 7)), ((Q(-1, 4), Q(3, 5), 2), Q(3, 7)),
            ((0, 2, 3), Q(1, 5)), ((2, 0, 3), Q(2, 7)), ((2, 3, 0), Q(3, 7))]:
        u, _ = se.sp.cy.velocity_time_jets(old.original(*amps), viscosity, 5)
        U, _ = se.sp.cy.velocity_time_jets(old.original(amps[0], 0, amps[2]), viscosity, 5)
        fixed = [se.Series.vscale(Q(1, factorial(n)),
                   se.Series.vsum(v, se.Series.vscale(-1, V)))
                 for n, (v, V) in enumerate(zip(u, U))]
        fixed_rows = family_rows(fixed, br.rational)
        substitution = dict(zip((a, b, c, snu), (*map(Q, amps), viscosity)))
        for name in rows:
            require(all(sym.expand(x.subs(substitution)-y) == 0
                        for x, y in zip(rows[name], fixed_rows[name])),
                    'TTR4: independent full NS derivative recurrence reconstructs '+name)
        fixtures.append(dict(amplitudes=list(map(str, amps)), nu=str(viscosity),
            coefficients={name:list(map(str, row)) for name,row in fixed_rows.items()},
            relative_modes=[len(set().union(*row)) for row in fixed]))
    return dict(formal={name:list(map(str, row)) for name,row in rows.items()},
        independent_fixtures=fixtures,
        actual_local_scope='Every fixed finite nondegenerate A,B,C and nu>0: positive intrinsic reserve recharge and quartic pressure work, negative joint intrinsic work for sufficiently small t>0; analytic local PDE transfer.',
        original_thermal_reserve='R(w0)=9*B^4/16, fixed before the actual history.',
        zero_allowance_obstruction='For every fixed nondegenerate A,B,C, a common short NS/Euler interval and sufficiently small positive viscosity give integral(10Q-C_heat-E_alpha)>theta*integralD_alpha for every theta in [0,1]. Analytic local uniform-in-viscosity transfer, not an exact finite-jet numerical certificate.',
        failed_claim='The thermal reserve needs no intrinsic nonlinear recharge payment.',
        not_refuted='Finite original-data history payment, Ben mechanism, full-family regularity or general NS regularity.')


def payment_checks():
    q, c, E, D, P, F, K, nu, theta = sym.symbols('Q C E D P F K nu theta', real=True)
    dF = 4*q-c/sym.Rational(5, 2)-D/sym.Rational(5, 2)+P
    require(sym.expand(sym.Rational(5, 2)*dF+D-E
                       -(10*q-c-E+sym.Rational(5, 2)*P)) == 0,
            'TTR5: the combined stock retains full reference pressure and earned diffusion')
    C4 = sym.symbols('C4', nonnegative=True)
    require(sym.expand(10*(1+2*C4)+(64+56*C4)-(74+76*C4)) == 0,
            'TTR5: the known full reference bounds the new parent reserve coefficient')
    return dict(exact_combined_balance='(5F/2)\'+D_alpha=10Q-C_heat-E_alpha+(5/2)DF[L_Uw]',
        complete_parent_price='|DR[L_Uw]|<=(74+76*C4)*g_W*F; same full known reference',
        conditional_payment='For every same-datum prefix, integral(10Q-C_heat-E_alpha)<=R_H+theta*integralD_alpha with finite original R_H and theta<1.',
        conditional_bound='F(T)<= [F0+(2/5)*max(R_H,0)]*exp(4*(1+2*C4)*G_W0).',
        remaining='The signed pressure-history premise is OPEN through the complete independent coupled-family transient; the thermal reserve does not prove it.')


def main():
    algebra = symbolic_checks()
    U = old.original(Q(3, 2), 0, Q(-2, 3))
    shifted = se.Series.vsum(f.fixture(), [{f.ORIGIN:f.QQ_I(Q(1, 11))},
                    {f.ORIGIN:f.QQ_I(Q(-2, 7))}, {f.ORIGIN:f.QQ_I(Q(3, 13))}])
    horizontal, chi, _ = ctr.geometry()
    thermal = [horizontal[0], horizontal[1],
               f.scale(Q(1, 2), f.mul(chi, ctr.wave((32, 0, 0))))]
    cases = [('full_3D', f.fixture(), U, Q(2, 7)),
        ('nonzero_mean', shifted, U, Q(3, 7)),
        ('original_relative', old.original(0, 1, 0), old.original(3, 0, 1), Q(1, 5000)),
        ('original_whole', old.original(3, 1, 1), [{}, {}, {}], Q(1, 5000)),
        ('constant', [{f.ORIGIN:f.QQ_I(1)}, {}, {}], [{}, {}, {}], Q(1)),
        ('positive_heat32', thermal, [{}, {}, {}], Q(1))]
    physical = [physical_fixture(*case) for case in cases]
    require(Q(physical[-1]['actual_joint_rate']) == Q(9149265313, 4294967296)
            and Q(physical[-1]['complete_heat']) > Q(physical[-1]['complete_diffusion']),
            'TTR3: the universal reserve pays the accepted actual positive heat-release datum')
    report = dict(algebra=algebra, physical_fixtures=physical,
        original_coupled_family=family_checks(), conditional_payment=payment_checks(),
        thermal_scope='All smooth solenoidal 3D periodic fields; same reserve and thermal bound for smooth solenoidal H4 fields on R3. Analytic multiplier and PDE estimates supported by exact algebra.',
        trust='Exact complete algebra and NS time recurrences; actual local intervals, multiplier bounds, history implication and continuation transfer are analytic, not new Lean PDE certificates.',
        compatibility='Complete physical w,U,canonical pressure,phases and spent reserve pass through every seam; no fresh allowance or parent restart.',
        forcing_boundary='The thermal estimate uses the heat operator and remains valid in a forced equation; complete actual balances then retain DR[force] and DF[force]. It alone cannot distinguish forced from unforced renewal.',
        full_family_closed=False, general_data_closed=False,
        source_sha256=hashlib.sha256(Path(__file__).read_bytes()).hexdigest())
    root = Path(__file__).resolve().parent
    report['dependencies_sha256'] = dict(sorted((p.name, hashlib.sha256(p.read_bytes()).hexdigest())
        for mod in tuple(sys.modules.values()) if (name := getattr(mod, '__file__', None))
        and (p := Path(name).resolve()).parent == root and p != Path(__file__).resolve()))
    Path(__file__).with_name('tracefree_thermal_reserve_results.json').write_text(json.dumps(report, indent=2)+'\n')
    print(json.dumps(dict(status='Complete thermal reserve and original coupled recharge checks passed',
        physical_fixtures=len(physical), independent_NS_fixtures=7,
        original_positive_recharge_coefficient='5227/5645376',
        source_sha256=report['source_sha256']), indent=2), flush=True)


if __name__ == '__main__':
    main()
