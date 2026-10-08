"""One original kinetic reserve for compensated parents at many scales.

Full pressure is not additive across the selected projections. Interactions,
unobserved modes and changing observation weights remain in the full defect.
Exact checks support the analytic arbitrary-history payment of the named
parent part, not a completed hidden-history or regularity estimate.
"""
import argparse
from fractions import Fraction as Q
import hashlib
import json
from pathlib import Path
import sympy as s
import parent_pressure_primitive as p

f = p.f


def dilate(field, k):
    p.require(isinstance(k, int) and k > 0, 'A nonzero integer periodic scale')
    return {tuple(k*j for j in mode): value for mode, value in field.items()}


def units(k):
    return [[dilate(field, k) for field in unit] for unit in p.bases()]


def projected(u, basis, ring):
    return [p.mean(f.dot(u, unit), ring)/s.Rational(str(norm))
            for unit, norm in zip(basis, (Q(1, 2), Q(1, 2), Q(1, 2), Q(1, 4)))]


def scale_checks():
    ring = f.QQ_I.poly_ring('a', 'b', 'c', 'd', 'nu')
    a, b, c, d, nu = ring.gens
    aa, bb, cc, dd, nn = ring.symbols
    reports = []
    for k in (1, 2, 3):
        basis = units(k)
        u = [f.add(*(f.scale(value, unit[j]) for value, unit in zip((a, b, c, d), basis)))
             for j in range(3)]
        pressure = f.tensor_pressure(f.tensor(u, u))
        rates = [f.add(f.scale(nu, f.lap(row)), f.scale(-1, f.adv(u, row)),
                       f.scale(-1, f.diff(pressure, j))) for j, row in enumerate(u)]
        actual = projected(rates, basis, ring)
        expected = (-nn*k*k*aa, -nn*k*k*bb,
                    -nn*k*k*cc-k*aa*dd/2, -2*nn*k*k*dd+k*aa*cc)
        for value, target in zip(actual, expected):
            p.zero(value-target, 'The complete physical projection retains the actual scale')
        P, Pm = p.pressure_work(u, pressure, ring)
        p.zero(P+k*aa*bb**2*cc*dd/12, 'Complete canonical scaled pressure')
        p.zero(Pm+k*aa*bb**2*cc*dd/4, 'Complete scaled shared pressure')
        # These identities test the exact representation transport, not
        # merely coefficients of a closed four-dimensional oscillator.
        base = [f.add(*(f.scale(value, unit[j]) for value, unit in zip((a, b, c, d), p.bases())))
                for j in range(3)]
        f.equal(pressure, dilate(f.tensor_pressure(f.tensor(base, base)), k),
                'Canonical pressure commutes with the complete Fourier injection')
        for row, original in zip(u, base):
            for j in range(3):
                f.equal(f.diff(row, j), f.scale(k, dilate(f.diff(original, j), k)),
                        'Exact derivative transport includes its scale factor')
        reports.append(dict(scale=k, complete_projected_rates=list(map(str, actual)),
                            full_pressure=str(P), shared_pressure=str(Pm)))
    return reports


def common_energy_identity():
    # Each e_j=(b_j²+c_j²)/2. Bessel gives E>=sum e_j and
    # Z>=sum k_j² e_j. All decomposition terms are nonnegative.
    E, Z = s.symbols('E Z')
    e = s.symbols('e0:3')
    x = s.symbols('product0:3')
    chi = s.symbols('chi0:3')
    k2 = (1, 4, 9)
    se, sz = sum(e), sum(v*w for v, w in zip(k2, e))
    product = sum(w*v for w, v in zip(chi, x))
    weighted = sum(z*w*v for z, w, v in zip(k2, chi, x))
    square_decomposition = ((E-se)*(E+se)
                            +sum(e[i]*e[j] for i in range(3) for j in range(3) if i != j)
                            +sum(v*v-w*q for v, w, q in zip(e, chi, x)))
    diffusion_decomposition = ((E-se)*Z+se*(Z-sz)
                               +sum(e[i]*k2[j]*e[j] for i in range(3) for j in range(3) if i != j)
                               +sum(z*(v*v-w*q) for z, v, w, q in zip(k2, e, chi, x)))
    p.zero(E*E-product-square_decomposition, 'One energy price pays every selected parent pair')
    p.zero(E*Z-weighted-diffusion_decomposition, 'One actual dissipation pays every selected scale')
    b, c, w = s.symbols('b c chi')
    p.zero(((b*b+c*c)/2)**2-w*b*b*c*c
           -(b*b-c*c)**2/4-(1-w)*b*b*c*c,
           'Observation weights in [0,1] preserve the nonnegative Bessel slack')
    return dict(original_price='alpha(E0²-sum chi_k(0)b_k(0)²c_k(0)²)',
                stock='J=alpha(E²-sum chi_k b_k²c_k²)>=0',
                exact_payment='Jprime+c_selected=-4nu alpha(EZ-sum k² chi_k b_k²c_k²)<=0',
                weight_work='alpha sum chi_kprime b_k²c_k² is included in c_selected',
                number_of_scales='Any finite number; no separate E0² allowance per scale',
                scope='Exact three-term decompositions and analytic Bessel argument for every finite set')


def complete_joint_fixture():
    ring = f.QQ_I
    selected = (1, 2)
    amplitudes = ((Q(1), Q(1), Q(1), Q(1, 5)),
                  (Q(-1, 4), Q(3, 5), Q(-4, 7), Q(1, 8)))
    chi, change = (Q(1, 2), Q(2, 3)), (Q(-1, 4), Q(2, 5))
    nu, beta, alpha = s.Rational(1, 17), s.Rational(1), s.Rational(4, 3)
    fields = [[f.add(*(f.scale(ring.from_sympy(s.Rational(str(value))), unit[j])
                        for value, unit in zip(values, units(k)))) for j in range(3)]
              for k, values in zip(selected, amplitudes)]
    u = [f.add(*(q[j] for q in fields)) for j in range(3)]
    f.equal(f.trace(f.jac(u)), {}, 'The complete interacting field is solenoidal')
    pressure = f.tensor_pressure(f.tensor(u, u))
    f.equal(pressure, f.green(f.trace(f.matmul(f.jac(u), f.jac(u)))),
            'Independent full canonical pressure retains every cross-scale source')
    tangent = [f.add(f.scale(ring.from_sympy(nu), f.lap(row)),
                     f.scale(-1, f.adv(u, row)), f.scale(-1, f.diff(pressure, j)))
               for j, row in enumerate(u)]
    E = p.mean(f.dot(u, u), ring)
    Z = sum(p.mean(f.mul(f.diff(row, j), f.diff(row, j)), ring)
            for row in u for j in range(3))
    Ep = 2*p.mean(f.dot(u, tangent), ring)
    p.zero(Ep+2*nu*Z, 'Actual full unforced energy retains cross-scale exchange')
    W = Wp = cost = coreP = unweightedP = cutoff = weighted = 0
    observed_tangent = [{}, {}, {}]
    reports = []
    for k, values, q, weight, derivative in zip(selected, amplitudes, fields, chi, change):
        rates = projected(tangent, units(k), ring)
        a, b, c, d = map(lambda v: s.Rational(str(v)), values)
        actual = projected(u, units(k), ring)
        for value, target in zip(actual, (a, b, c, d)):
            p.zero(value-target, 'Different observed scales retain their complete shared coefficients')
        fb, fc = rates[1]+nu*k*k*b, rates[2]+nu*k*k*c+k*a*d/2
        pq = f.tensor_pressure(f.tensor(q, q))
        Pq, Pmq = p.pressure_work(q, pq, ring)
        pressure_part = 4*(Pq+beta*Pmq)
        feedback_part = 2*alpha*(b*c*c*fb+b*b*c*fc)
        p.zero(pressure_part+feedback_part
               -2*alpha*(b*c*c*rates[1]+b*b*c*rates[2])-4*nu*k*k*alpha*b*b*c*c,
               'The full actual derivative and all parent feedback are retained at each scale')
        W += alpha*weight*b*b*c*c
        Wp += alpha*derivative*b*b*c*c+2*alpha*weight*(b*c*c*rates[1]+b*b*c*rates[2])
        cutoff += alpha*derivative*b*b*c*c
        coreP += weight*pressure_part
        unweightedP += pressure_part
        cost += weight*(pressure_part+feedback_part)+alpha*derivative*b*b*c*c
        weighted += weight*k*k*b*b*c*c
        for j in range(3):
            observed_tangent[j] = f.add(observed_tangent[j],
                *(f.scale(ring.from_sympy(rate), unit[j]) for rate, unit in zip(rates, units(k))))
        reports.append(dict(scale=k, amplitudes=list(map(str, values)),
                            full_projected_rates=list(map(str, rates)),
                            feedback_b=str(fb), feedback_c=str(fc),
                            weight=str(weight), weight_derivative=str(derivative)))
    p.zero(cost-Wp-4*nu*alpha*weighted, 'Changing the observer pays its complete weight derivative')
    p.zero(2*alpha*E*Ep-Wp+cost+4*nu*alpha*(E*Z-weighted),
           'One original stock pays the complete multiscale compensated cost')
    p.require(E*E >= W/alpha and E*Z >= weighted, 'Both complete physical Bessel slacks are nonnegative')
    hidden = [f.add(row, f.scale(-1, observed)) for row, observed in zip(tangent, observed_tangent)]
    p.require(any(hidden), 'The complete joint field generates unobserved fluid; it is not an invariant manifold')
    fullP, fullPm = p.pressure_work(u, pressure, ring)
    p.require(4*(fullP+beta*fullPm) != unweightedP,
              'The complete physical pressure work is not the sum of the separate-scale works')
    H = 4*(fullP+beta*fullPm)-cost
    p.zero(4*(fullP+beta*fullPm)-Wp-4*nu*alpha*weighted-H,
           'Every mixed pressure and adaptive-weight cost remains in the full defect')
    return dict(physical_energy=str(E), full_energy_rate=str(Ep), full_pressure=str(fullP),
                full_shared_pressure=str(fullPm), full_pressure_part=str(4*(fullP+beta*fullPm)),
                selected_parent_pressure_part=str(coreP), unweighted_parent_pressure_part=str(unweightedP),
                weight_motion_cost=str(cutoff), original_stock=str(alpha*E*E-W),
                complete_remaining_defect=str(s.factor(H)), hidden_output_supports=list(map(len, hidden)),
                parents=reports, scope='Complete smooth physical datum and actual NS tangent with two interacting scales and evolving weights; not a closed modal flow or whole-history hidden payment')


def main(args):
    result = dict(status='Complete multiscale parent-reserve checks passed',
                  scaled_projection=scale_checks(), one_original_energy=common_energy_identity(),
                  full_joint_fixture=complete_joint_fixture(),
                  source_sha256=hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
                  scope='Analytic all-history payment of compensated selected parents at any finite number of scales, with exact checks; the full remaining signed pressure history is open')
    result['dependencies_sha256'] = p.cj.dependencies()
    Path(args.out).write_text(json.dumps(result, indent=2)+'\n')
    print(json.dumps({k: v for k, v in result.items() if k != 'dependencies_sha256'}, indent=2), flush=True)


if __name__ == '__main__':
    parser = argparse.ArgumentParser()
    parser.add_argument('--out', required=True)
    main(parser.parse_args())
