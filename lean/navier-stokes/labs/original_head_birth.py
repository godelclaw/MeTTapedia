#!/usr/bin/env python3
"""Complete original NS head birth and its joint pressure/parent payment.

Full Fourier recurrences retain every spatial output and independent
original A,B,C,nu. They verify the nodal coefficients underlying the
analytic local negative-head calculation. Positive-part asymptotics,
actual PDE transfer and strict integrated signs are analytic, not new
Lean certificates or an arbitrary-horizon family payment.
"""
from fractions import Fraction as Q
from math import factorial
import hashlib
import json
from pathlib import Path
import sys

import sympy as sym
import positive_head_reserve as ph

f, ctr, old, rc, se = ph.f, ph.ctr, ph.old, ph.rc, ph.se
require = ph.require
INHERITED_RECEIPT = 'c55e868ecf94ca5c6c13fe11f8f1c95327318e847c0addbd9ce1fc0b060d4ccc'


def node(field, sheet):
    """Exact restriction to sin(z)=sheet, cos(z)=0, including all modes."""
    result = {}
    for (kx, ky, kz), value in field.items():
        key = (kx, ky, 0)
        result[key] = result.get(key, f.ZERO)+(f.II*sheet)**kz*value
    return {key: value for key, value in result.items() if value}


def sources(w, U, nu):
    ser = se.Series(3)
    b = [f.add(p, f.scale(Q(1, 2), s))
         for p, s in zip(ser.pressure(w, w), ser.dot(w, w))]
    N = ser.bilinear(w, w)
    q = ser.scale(2, ser.pressure(w, N))
    legs = [ser.bilinear(U, w), ser.bilinear(w, U)]
    ell_legs = [[f.add(p, s) for p, s in zip(
                ser.scale(2, ser.pressure(w, leg)), ser.dot(w, leg))]
                for leg in legs]
    ell = [f.add(*rows) for rows in zip(*ell_legs)]
    heat, rho, d = [], [], []
    for n in range(3):
        matrix = [[f.add(*(f.mul(f.diff(w[a][i], j),
                       f.diff(w[n-a][k], j))
                       for a in range(n+1) for j in range(3)))
                   for k in range(3)] for i in range(3)]
        rho.append(f.trace(matrix))
        d.append(f.add(rho[-1], f.scale(2, f.tensor_pressure(matrix))))
        heat.append(f.scale(nu, f.add(f.lap(b[n]), f.scale(-1, d[-1]))))
        adv = f.add(*(f.adv(w[a], b[n-a]) for a in range(n+1)))
        f.equal(f.scale(n+1, b[n+1]),
                f.add(heat[n], q[n], ell[n], f.scale(-1, adv)),
                'OHB1: the complete actual Bernoulli equation retains heat, pressure, transport and both parents')
        tangent = ser.vsum(ser.vscale(nu, [f.lap(v) for v in w[n]]),
                          N[n], legs[0][n], legs[1][n])
        rc.equal_vectors(ser.vscale(n+1, w[n+1]), tangent,
                'OHB1: every original relative coefficient reconstructs the full unforced NS tangent')
    require(all(not rc.divergence(v) for v in w+U),
            'OHB1: all original and generated coefficient fields remain solenoidal')
    return dict(b=b, q=q, ell=ell, ell_legs=ell_legs,
                heat=heat, rho=rho, d=d)


def family_checks():
    ring = f.QQ_I.poly_ring('A', 'B', 'C', 'nu')
    A, B, C, nu = ring.gens
    U0 = se.Series.vsum(se.Series.vscale(A, old.original(1, 0, 0)),
                        se.Series.vscale(C, old.original(0, 0, 1)))
    u0 = se.Series.vsum(U0, se.Series.vscale(B, old.original(0, 1, 0)))
    u, U = old.coefficient_jets(u0, nu, 3), old.coefficient_jets(U0, nu, 3)
    w = [se.Series.vsum(v, se.Series.vscale(-1, V)) for v, V in zip(u, U)]
    data = sources(w, U, nu)
    cosx, sinx, cosy, cosz = (ctr.wave((1, 0, 0)), ctr.wave((1, 0, 0), True),
                             ctr.wave((0, 1, 0)), ctr.wave((0, 0, 1)))
    phase = f.mul(cosx, cosy)
    tilt = f.mul(sinx, phase)
    square = f.mul(cosz, cosz)
    f.equal(data['heat'][0], f.scale(-nu*B*B, square),
            'OHB2: the original complete heat source vanishes quadratically on the sheets')
    for sheet in (1, -1):
        expected_b3 = f.add(f.scale(Q(13, 891)*sheet*A*B**3*C, phase),
                            f.scale(Q(-14, 243)*A*B*B*C*C, tilt))
        expected_q2 = f.scale(Q(13, 297)*sheet*A*B**3*C, phase)
        expected_ell2 = f.scale(Q(-14, 81)*A*B*B*C*C, tilt)
        f.equal(node(data['b'][3], sheet), expected_b3,
                'OHB2: complete independent parameters give the actual cubic nodal head')
        f.equal(node(data['q'][2], sheet), expected_q2,
                'OHB2: the complete intrinsic pressure source keeps its sheet and shared phase')
        f.equal(node(data['ell'][2], sheet), expected_ell2,
                'OHB2: both complete evolving parents produce the required nodal head change')
        f.equal(f.scale(3, expected_b3), f.add(expected_q2, expected_ell2),
                'OHB2: the actual head birth is paid by the complete pressure and parent equation')
        for k, weight in enumerate((1, 55)):
            f.equal(node(data['ell_legs'][k][2], sheet),
                    f.scale(Q(-weight, 324)*A*B*B*C*C, tilt),
                    'OHB2: each pressure-projected parent leg remains in the exact joint birth')
        for name, count in (('b', 3), ('q', 2), ('ell', 2), ('heat', 3)):
            require(all(not node(v, sheet) for v in data[name][:count]),
                    'OHB2: all lower nodal coefficients vanish in the complete '+name)
        for name in ('rho', 'd'):
            for n, value in enumerate((B*B, -2*nu*B*B, 2*nu*nu*B*B)):
                f.equal(node(data[name][n], sheet), {f.ORIGIN: value},
                        'OHB2: the full viscous matrix source retains its nodal trace')
        require(all(not node(v, sheet) for v in w[1]),
                'OHB2: the complete first generated velocity vanishes on the original sheets')
        f.equal(node(f.diff(data['b'][2], 2), sheet),
                f.scale(Q(-1, 9)*A*B*B*C, f.mul(sinx, cosy)),
                'OHB2: the second-order normal tilt is retained, not a frozen sheet')

    fixtures = []
    cases = [((1, 1, 1), Q(1, 500)), ((3, 1, 1), Q(1, 5000)),
             ((1, 1, 2), Q(2, 7)), ((2, -1, 3), Q(3, 7)),
             ((Q(-1, 4), Q(3, 5), 2), Q(1, 5)),
             ((0, 2, 3), Q(1, 5)), ((2, 0, 3), Q(2, 7)),
             ((2, 3, 0), Q(3, 7))]
    for amps, viscosity in cases:
        uj, _ = se.sp.cy.velocity_time_jets(old.original(*amps), viscosity, 3)
        Uj, _ = se.sp.cy.velocity_time_jets(old.original(amps[0], 0, amps[2]), viscosity, 3)
        fixed_u = [se.Series.vscale(Q(1, factorial(n)), v) for n, v in enumerate(uj)]
        fixed_U = [se.Series.vscale(Q(1, factorial(n)), v) for n, v in enumerate(Uj)]
        fixed_w = [se.Series.vsum(v, se.Series.vscale(-1, V))
                   for v, V in zip(fixed_u, fixed_U)]
        fixed = sources(fixed_w, fixed_U, viscosity)
        values = dict(zip(map(ring.to_sympy, ring.gens), (*map(Q, amps), viscosity)))

        def specialize(field):
            result = {}
            for key, value in field.items():
                value = ring.to_sympy(ring.convert(value)).subs(values)
                if value:
                    result[key] = f.QQ_I.convert(value)
            return result

        for actual, original in zip(fixed_u+fixed_U+fixed_w, u+U+w):
            rc.equal_vectors(actual, list(map(specialize, original)),
                    'OHB3: independent full NS derivative recurrences agree before any restriction')
        for name in ('b', 'q', 'ell', 'heat', 'rho', 'd'):
            for actual, original in zip(fixed[name], data[name]):
                f.equal(actual, specialize(original),
                        'OHB3: the independent complete recurrence retains every '+name+' output')
        for actual, original in zip(fixed['ell_legs'], data['ell_legs']):
            for a, b in zip(actual, original):
                f.equal(a, specialize(b),
                        'OHB3: independent reconstruction retains both complete pressure parents')
        if 0 in amps:
            require(all(not any(v) for v in fixed_w[1:]) if amps[1] == 0 else
                    all(not v for v in fixed['q']),
                    'OHB3: degenerate original faces have no geometric birth')
        fixtures.append(dict(amplitudes=list(map(str, amps)), nu=str(viscosity),
            relative_modes=[len(set().union(*v)) for v in fixed_w],
            full_pressure_modes=list(map(len, fixed['q']))))
    return dict(b3_sheet='A*B^2*C*cos(x)*cos(y)*(39*sheet*B-154*C*sin(x))/2673',
        q2_sheet='13*sheet*A*B^3*C*cos(x)*cos(y)/297',
        parent2_sheet='-14*A*B^2*C^2*sin(x)*cos(x)*cos(y)/81',
        parent_leg_ratio='1:55; both pressure-projected legs retained',
        heat_sheet_through_order2='0',
        initial_normal_curvature='B^2/2 in b=(B^2/2)*r^2+...',
        retained_sheet_tilt='normal derivative of b2 = -A*B^2*C*sin(x)*cos(y)/9',
        independent_fixtures=fixtures,
        full_relative_modes=[len(set().union(*v)) for v in w],
        full_pressure_modes=list(map(len, data['q'])))


def moment_checks():
    a, c, r, t = sym.symbols('a c r t', positive=True)
    width = sym.sqrt(a/c)
    first = sym.simplify(sym.integrate(a-c*r*r, (r, -width, width)))
    second = sym.simplify(sym.integrate((a-c*r*r)**2, (r, -width, width)))
    gradient = sym.simplify(sym.integrate((2*c*r)**2, (r, -width, width)))
    require(first == 4*a**sym.Rational(3, 2)/(3*sym.sqrt(c))
            and second == 16*a**sym.Rational(5, 2)/(15*sym.sqrt(c))
            and gradient == 8*sym.sqrt(c)*a**sym.Rational(3, 2)/3,
            'OHB4: exact transverse moments retain negative head and its complete diffusion')
    require(sym.simplify(2*c*first-gradient) == 0,
            'OHB4: leading heat change equals the retained diffusion change')
    stock = 3*second*t**sym.Rational(15, 2)
    require(sym.simplify(sym.diff(stock, t)
                         -18*a*first*t**sym.Rational(13, 2)) == 0,
            'OHB4: the complete source correction accounts for the changing physical stock')
    x = sym.symbols('x', positive=True)
    require(sym.diff(x**sym.Rational(3, 2), x) == 3*sym.sqrt(x)/2,
            'OHB4: the paired signed power is strictly increasing on each side of zero')
    di, dh, g, nu, theta = sym.symbols('di dh g nu theta', real=True)
    delta_D, delta_H = -6*nu*g, -dh-6*nu*g
    require(sym.expand(di+delta_H-theta*delta_D
                       -(di-dh-6*nu*(1-theta)*g)) == 0,
            'OHB4: the sufficient pressure-history bill retains the full viscous stock change')
    return dict(transverse_first=str(first), transverse_squared=str(second),
        transverse_gradient=str(gradient),
        negative_head_stock='Kminus=(16/(5 sqrt(c)))*sum_integral(a_sheet^(5/2))*t^(15/2)+o(t^(15/2))',
        stock_rate='Kminus_prime=(24/sqrt(c))*sum_integral(a_sheet^(5/2))*t^(13/2)+o(t^(13/2))>0',
        complete_heat_change='Hplus-H=-16nu sqrt(c)*sum_integral(a_sheet^(3/2))*t^(9/2)+o(t^(9/2))',
        complete_diffusion_change='Dplus-D_J has the same t^(9/2) coefficient as the heat change.',
        heat_stock_variation='DKminus[nu Delta w]=o(t^(13/2)); all three original nodal heat coefficients vanish.',
        complete_pressure_bill_change='(Iplus+Hplus-theta Dplus)-(I_J+H_J-theta D_J)=(Iplus-I_J)-DKminus[nu Delta w]-6nu(1-theta)||grad bminus||_2^2. It is strictly negative on an actual short original interval, simultaneously for every theta in[0,1]. Both complete parent corrections are also favorable there.',
        normalization='sum_integral=(2pi)^(-3)*sum over two sheets integral dxdy; c=B^2/2, a_sheet=max(-b3_sheet,0).',
        actual_transfer='For each fixed nondegenerate finite A,B,C and nu>0, actual C4 local NS regularity and r=t^(3/2)*zeta give these asymptotics by dominated convergence. The clipped stock is not assigned an analytic time series.')


def phase_checks():
    def positive_power(value, exponent):
        return sym.Rational(value)**exponent if value > 0 else sym.Integer(0)

    def odd_power(value):
        return sym.Rational(value)*sym.sqrt(abs(sym.Rational(value)))

    rows = []
    for B in (Q(1), Q(-1), Q(2, 3)):
        for delta, tilt in ((Q(2, 3), Q(0)), (Q(-2, 3), Q(1)),
                            (Q(2, 3), Q(-100)), (Q(-3, 7), Q(200))):
            intrinsic, parent, stock = sym.Integer(0), sym.Integer(0), sym.Integer(0)
            alpha = 39*B
            for sign in (1, -1):
                for sheet in (1, -1):
                    h = sign*delta*(sheet*alpha-tilt)
                    q = 117*sheet*B*sign*delta
                    ell = -3*tilt*sign*delta
                    negative = positive_power(-h, sym.Rational(3, 2))
                    intrinsic += q*negative
                    parent += ell*negative
                    stock += positive_power(-h, sym.Rational(5, 2))
            weight = sym.Rational(abs(delta))**sym.Rational(5, 2)
            plus, minus = odd_power(alpha+tilt), odd_power(alpha-tilt)
            require(sym.simplify(intrinsic+117*B*weight*(minus+plus)) == 0
                    and sym.simplify(parent-3*tilt*weight*(minus-plus)) == 0
                    and sym.simplify(intrinsic+parent+3*stock) == 0,
                    'OHB5: both sheets and shared phases give the exact complete stock payment')
            require(bool(intrinsic < 0) and bool(parent <= 0),
                    'OHB5: independent signed ratios retain favorable joint intrinsic and parent corrections')
            rows.append(dict(B=str(B), delta=str(delta), r=str(tilt),
                        intrinsic=str(sym.simplify(intrinsic)),
                        parent=str(sym.simplify(parent))))
    # A local adverse patch in the actual A=B=1,C=2 nodal coefficient field.
    B, C, sinx, cosx = Q(1), Q(2), Q(3, 5), Q(4, 5)
    delta = B*B*C*cosx/Q(2673)
    h = delta*(39*B-154*C*sinx)
    q = 117*B*delta
    require(h == Q(-24, 275) and q == Q(104, 1485) and q > 0 and h < 0,
            'OHB5: a complete original-family nodal patch refutes pointwise favorable intrinsic clipping')
    return dict(pairing_fixtures=rows,
        actual_adverse_patch=dict(A='1', B='1', C='2', sheet=1,
                    sin_x='3/5', cos_x='4/5', cos_y='1',
                    b3=str(h), q2=str(q), local_intrinsic_correction='positive'),
        paired_sign='Let F(x)=x sqrt(abs(x)), alpha=39B, r=154C sin(x), delta=A B^2 C cos(x)cos(y)/2673. Pair y and y+pi and both sheets. Intrinsic: -117B|delta|^(5/2)[F(alpha-r)+F(alpha+r)]<0 where delta!=0. Parent: 3r|delta|^(5/2)[F(alpha-r)-F(alpha+r)]<=0, strict where r delta!=0.',
        sign_proof='F is continuous, odd and strictly increasing. The intrinsic bracket has sign B; the parent bracket has sign -r. Both complete spatial integrals are strict for ABC!=0.',
        intrinsic_asymptotic='Iplus-I=(8/sqrt(c))*sum_integral(q2_sheet*a_sheet^(3/2))*t^(13/2)+o(t^(13/2))<0',
        parent_asymptotic='Pplus-P_J=(8/sqrt(c))*sum_integral(parent2_sheet*a_sheet^(3/2))*t^(13/2)+o(t^(13/2))<0',
        parent_leg_corrections='The two complete parent corrections have fractions 1/56 and 55/56 of the leading combined correction.',
        scope='Actual sufficiently short original unforced intervals for every fixed finite nondegenerate A,B,C and positive nu. No favorable pointwise sign, arbitrary-horizon reserve, family closure or whole-space transfer inferred.')


def main():
    root = Path(__file__).resolve().parent
    predecessor = root/'positive_head_reserve_results.json'
    require(hashlib.sha256(predecessor.read_bytes()).hexdigest() == INHERITED_RECEIPT,
            'OHB6: the accepted complete physical head identities and original onset receipt remain unchanged')
    inherited = json.loads(predecessor.read_text())
    require(inherited['source_sha256'] == hashlib.sha256((root/'positive_head_reserve.py').read_bytes()).hexdigest(),
            'OHB6: the accepted positive-head source remains unchanged')
    for name, digest in inherited['dependencies_sha256'].items():
        require(hashlib.sha256((root/name).read_bytes()).hexdigest() == digest,
                'OHB6: each accepted complete physical mathematical input is pinned')
    report = dict(original_family=family_checks(), transverse_moments=moment_checks(),
        complete_joint_phase=phase_checks(), inherited_receipt_sha256=INHERITED_RECEIPT,
        complete_balance='billplus=billold-Kminus_prime-6nu||grad bminus||_2^2. Intrinsic, both parents and complete heat/diffusion are retained; Kminus(w0)=0.',
        compatibility='Carry full fluid, pressure, shared phases, generated parents and changing Kminus through every seam. A positive initial birth is not a new original allowance.',
        forcing_boundary='An external fluid force adds its complete Bernoulli variation Dp(w)[force]+w.force to the birth equation and DJplus[force] to the stock balance. The unforced joint phase law does not discard these costs.',
        trust='Exact complete Fourier recurrences, independent NS derivatives and transverse/phase algebra; actual PDE intervals, clipped asymptotics and strict integrated signs analytic, not newly Lean-certified.',
        full_original_transient_paid=False, full_independent_family_closed=False,
        general_data_closed=False, whole_space_transfer=False,
        remaining='One original finite R_H must pay integral(Iplus+Hplus)<=R_H+theta integralDplus, theta<1, before every same-datum smooth prefix through the prescribed horizon. Later geometric renewal remains open.',
        source_sha256=hashlib.sha256(Path(__file__).read_bytes()).hexdigest())
    report['dependencies_sha256'] = dict(sorted((p.name, hashlib.sha256(p.read_bytes()).hexdigest())
        for module in tuple(sys.modules.values()) if (name := getattr(module, '__file__', None))
        and (p := Path(name).resolve()).parent == root and p != Path(__file__).resolve()))
    Path(__file__).with_name('original_head_birth_results.json').write_text(json.dumps(report, indent=2)+'\n')
    print(json.dumps(dict(status='Complete original head birth and joint phase checks passed',
        independent_NS_recurrences=8, paired_phase_fixtures=12,
        original_intrinsic_clipping_correction='strictly negative at order t^(13/2)',
        original_complete_parent_correction='strictly negative at order t^(13/2)',
        full_original_transient_paid=False, source_sha256=report['source_sha256']), indent=2), flush=True)


if __name__ == '__main__':
    main()
