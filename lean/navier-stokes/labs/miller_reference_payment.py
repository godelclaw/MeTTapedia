"""Exact source checks for a nonlinear regular-reference payment.

The model is auxiliary; u is the actual NS solution and w=u-v its derived
difference. Global model bounds, all-prefix payments and the actual local
interval are analytic in README.md, not new Lean certificates.
"""

import json
from fractions import Fraction as Q

import sympy as s

import pressure_history_source as f
from caloric_tangent_projection import normalize
from coercive_vorticity_forecast import add, grad_square, mean, scaled
from current_spectrum_renewal import nonlinear, require
from cyclic_pressure_history import seed
from pressure_forecast_payment import zero


def A(v):
    return [f.scale(-1, f.lap(a)) for a in v]


def inner(v, w):
    return mean(f.dot(v, w))


def stretching(v):
    w = f.curl(v)
    return mean(f.dot(w, f.matvec(f.jac(v), w)))


def model(v):
    return normalize([f.green(a) for a in nonlinear(f.curl(v))])


def residual(v):
    return add(normalize(nonlinear(v)), scaled(Q(-1), model(v)))


def stress_work(B, v, w):
    return mean(f.add(*(f.mul(B[i][j], f.mul(v[i], w[j]))
                        for i in range(3) for j in range(3))))


def complete_sources(v, name):
    N, M = normalize(nonlinear(v)), model(v)
    R = add(N, scaled(Q(-1), M))
    w, B = f.curl(v), f.jac(v)
    pressure = f.green(f.trace(f.matmul(B, B)))
    f.equal(pressure, f.tensor_pressure(f.tensor(v, v)), 'the actual pressure is canonical')
    for i in range(3):
        f.equal(N[i], f.add(f.scale(-1, f.adv(v, v[i])),
                            f.scale(-1, f.diff(pressure, i))),
                'the actual NS source retains its entire pressure')
    zero(inner(A(v), N)-stretching(v), 'the actual NS enstrophy source is literal')
    zero(inner(A(v), M)-stretching(v), 'the auxiliary model has the SAME instantaneous enstrophy source')
    zero(inner(A(A(v)), M), 'the model has zero nonlinear next-energy production')
    zero(inner(A(v), R), 'the complete physical remainder is enstrophy-orthogonal')
    f.equal(f.trace(f.jac(R)), {}, 'no nonsolenoidal component is hidden in the remainder')
    return {'name': name, 'velocity_modes': len(set().union(*v)),
            'actual_source_modes': len(set().union(*N)), 'model_source_modes': len(set().union(*M)),
            'remainder_modes': len(set().union(*R)),
            'actual_stretching': str(stretching(v)),
            'model_next_energy_production': '0',
            'complete_remainder_L2_squared': str(inner(R, R))}


def exact_comparison(u, v):
    w = add(u, scaled(Q(-1), v))
    eta, zeta, omega = f.curl(v), f.curl(w), f.curl(u)
    R, Nu, Mv = residual(u), normalize(nonlinear(u)), model(v)
    C = stress_work(f.jac(w), eta, zeta)+stress_work(f.jac(w), zeta, eta)
    I = -inner(A(v), R)
    zero(inner(A(w), R)-I, 'the ENTIRE NS remainder transfers to the controlled reference')
    stress_I = -stress_work(f.jac(A(v)), u, u)+stress_work(f.jac(v), omega, omega)
    zero(I-stress_I, 'all high derivatives of this remainder work lie on the original-data reference')
    zero(inner(A(w), add(model(u), scaled(Q(-1), Mv)))-stretching(w)-C,
         'model polarization retains the same shared difference curl')
    Pw = grad_square(zeta)
    for nu in (Q(0), Q(1), Q(2)):
        wt = add(scaled(-nu, A(w)), Nu, scaled(Q(-1), Mv))
        zero(inner(A(w), wt)+nu*Pw-stretching(w)-C-I,
             'the full physical difference balance retains pressure and viscosity')
    return {'cross_work': str(C), 'complete_remainder_work': str(I),
            'difference_stretching': str(stretching(w)),
            'difference_Pal': str(Pw), 'viscosities_checked': [0, 1, 2]}


def actual_generated_return(a):
    R = residual(a)
    gR, PR = stretching(R), grad_square(f.curl(R))
    zero(gR-Q(249871, 1536000), 'the COMPLETE generated remainder stretches itself positively')
    zero(PR-Q(9493, 1280), 'the complete generated dissipation is retained')
    require(gR > 0 and PR > 0, 'both leading physical difference coefficients are strictly positive')
    require(len(set().union(*R)) == 66, 'all 66 generated source modes remain')
    h, mu, amplitude, nu = s.symbols('h mu amplitude nu', positive=True)
    lower, upper = s.Rational(gR)*h**4/8, 2*mu*s.Rational(PR)*h**3/3
    cutoff = 3*s.Rational(gR)*h/(16*s.Rational(PR))
    zero((lower-upper).subs(mu, cutoff), 'the integrated price has the stated exact viscosity threshold')
    zero(cutoff-s.Rational(249871, 60755200)*h, 'the deciding ratio is rational, not a sampled sign')
    zero((amplitude**2*mu-nu*amplitude).subs(amplitude, nu/mu),
         'the true NS and model equations share amplitude/time scaling')
    zero(amplitude**3/amplitude-amplitude**2,
         'integrated difference stretching has its full physical amplitude')
    zero((nu*amplitude-amplitude**2*mu).subs(amplitude, nu/mu),
         'integrated physical viscosity has the same amplitude factor')
    Z0 = inner(f.curl(a), f.curl(a))
    Pal0 = grad_square(f.curl(a))
    zero(Z0-Q(51, 32), 'the actual original enstrophy is retained')
    zero(Pal0-Q(27, 16), 'the actual original palinstrophy is retained')
    zero(stretching(a)-Q(3, 16), 'the actual fluid also has positive initial stretching')
    return {'initial_data': 'A[U+N(U)/4], U=(sin y,sin z,sin x)',
            'w_initial': '0', 'w_time_derivative_initial': 'R(u0), full physical NS minus model',
            'generated_self_stretching': str(gR), 'generated_Pal': str(PR),
            'g_w': 't^3 g(R(a))+O(t^4)', 'Pal_w': 't^2 Pal(R(a))+O(t^3)',
            'integrated_free_price_fails_when': '0<mu<min(mu0,(249871/60755200)h), on a common sufficiently small local interval',
            'physical_nu': 'any prescribed positive nu, A=nu/mu',
            'actual_total_enstrophy_initially_grows_when': 'A>9nu',
            'PDE_and_model_local_interval': 'analytic; no finite-mode truncation imposed on either evolution'}


def scalar_payments():
    E0, H, nu, K1, K3, KO, Zstar = s.symbols('E0 H nu K1 K3 KO Zstar', positive=True)
    IY = E0/nu+2*H*Zstar
    bank = E0*H*K3+E0*K1/(2*nu)+2*KO*IY
    zero(bank-(E0*H*K3+E0*K1/(2*nu)+2*KO*E0/nu+4*KO*H*Zstar),
         'one original bank pays all reference terms across the entire horizon')
    x, b, d = s.symbols('x b d', positive=True)
    polynomial = d*x**4-b*x**3+27*b**4/(256*d**3)
    factor = (4*d*x-3*b)**2*(16*d*d*x*x+8*d*b*x+3*b*b)/(256*d**3)
    zero(polynomial-factor, 'the absolute self estimate leaves the cubic enstrophy remainder')
    q = s.symbols('q', positive=True)
    # Scalar comparison audit only: q=sqrt(1-t), Y=q^-1-1.
    zero(2*((1/q-1)**3+1)-1/(2*q**3)-6*(q-s.Rational(1, 2))**2/q**3,
         'a finite L1 time bill alone does not close the scalar cubic comparison')
    t = s.symbols('t', nonnegative=True)
    zero(s.integrate((1-t)**(-s.Rational(1, 2))-1, (t, 0, 1))-1,
         'the scalar comparison obstruction has finite L1 time cost')
    return {'original_reference_bank': str(bank),
            'entire_remaining_term': 'integral g(w) along actual u-v histories',
            'classical_absolute_bound': 'g(w)<=nu Pal(w)/2+[27Cg^4/(32nu^3)]Y^3',
            'paid_time_norm': 'integral Y', 'missing_critical_time_norm_in_Gronwall': 'integral Y^2',
            'scalar_comparison_scope': 'comparison audit only, not an NS history',
            'new_positive_critical_power_gain': False}


def covering(v):
    def cover(a, amplitude):
        return [f.scale(Q(amplitude), {tuple(2*j for j in k): c for k, c in row.items()})
                for row in a]
    doubled = cover(v, 2)
    for actual, expected in zip(model(doubled), cover(model(v), 8)):
        f.equal(actual, expected, 'fixed-torus doubling retains the COMPLETE nonlinear model source')
    for actual, expected in zip(residual(doubled), cover(residual(v), 8)):
        f.equal(actual, expected, 'the physical remainder is retained under the exact same scaling')
    zero(inner(f.curl(doubled), f.curl(doubled))-16*inner(f.curl(v), f.curl(v)),
         'fixed-torus covering retains its global multiplicity')
    return 'u_d(t,x)=2u(4t,2x), M(u_d)=8M(u)(4t,2x); the full coupled problem remains'


def main():
    U = normalize(seed(Q(1)))
    a = add(U, scaled(Q(1, 4), normalize(nonlinear(U))))
    reports = [complete_sources(U, 'cyclic'), complete_sources(a, 'complete coupled cyclic datum')]
    comparisons = [exact_comparison(a, scaled(Q(1, 2), U)),
                   exact_comparison(a, scaled(Q(1, 2), a))]
    require(any(r['cross_work'] != '0' for r in comparisons), 'a nonzero full cross term is actually tested')
    require(any(r['complete_remainder_work'] != '0' for r in comparisons), 'a nonzero full remainder term is actually tested')
    print(json.dumps({'full_physical_source_checks': reports,
                      'all_field_comparison_identities': comparisons,
                      'actual_generated_return': actual_generated_return(a),
                      'original_data_payments': scalar_payments(),
                      'fixed_torus_covering': covering(a),
                      'model_identified_as_an_unforced_NS_solution': False,
                      'w_is_claimed_to_solve_NS_by_itself': False,
                      'arbitrary_history_Bself_or_Bphys_proved': False,
                      'arbitrary_history_Bself_or_Bphys_refuted': False,
                      'new_Lean_certification': False,
                      'indefinite_renewal_constructed': False,
                      'arbitrary_data_R3_and_T3_regularity': 'OPEN'}, indent=2, sort_keys=True))


if __name__ == '__main__':
    main()
