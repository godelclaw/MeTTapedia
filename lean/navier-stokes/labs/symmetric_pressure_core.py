"""Full pressure feedback at an actual symmetry-preserved NS observation.

The exact Fourier and matrix checks support the analytic NS symmetry,
maximum-persistence and short-time arguments in README.md. No invariant
open neighborhood, closed Fourier evolution or new Lean proof is asserted.
"""

import json
from fractions import Fraction as Q
from itertools import product

import sympy as s

import pressure_history_source as f
from caloric_tangent_projection import normalize
from coercive_vorticity_forecast import add, scaled
from critical_direction_action import sine
from cyclic_pressure_history import seed
from pressure_forecast_payment import require, zero
from strain_shape_history import complete_strain_source


L = Q(106176, 162565)
M = Q(320000, 375193)
EPSILON = Q(1, 4096)
P = s.Matrix([[0, 1, 0], [0, 0, 1], [1, 0, 0]])


def rotate(u):
    return [f.clean({(k[1], k[2], k[0]): c for k, c in u[j].items()}) for j in (1, 2, 0)]


def invert(u):
    return [f.clean({tuple(-j for j in k): c for k, c in entry.items()}) for entry in u]


def scalar_rotate(a):
    return f.clean({(k[1], k[2], k[0]): c for k, c in a.items()})


def value_at_corner(a, signs):
    total = f.ZERO
    for k, coefficient in a.items():
        # Integer parity avoids float powers for negative Fourier indices.
        phase = 1
        for j, power in enumerate(k):
            phase *= -1 if signs[j] == -1 and power % 2 else 1
        total += phase*coefficient
    require(not total.y, 'the exact corner observation is real')
    return s.Rational(str(total.x))


def hessian_at_corner(p, signs=(1, 1, 1)):
    return s.Matrix([[value_at_corner(f.diff(f.diff(p, i), j), signs)
                      for j in range(3)] for i in range(3)])


def matrix_symmetry():
    variables = s.symbols('b0:9')
    B = s.Matrix(3, 3, variables)
    equations = list(B*P-P*B)+[s.trace(B)]
    matrix, _ = s.linear_eq_to_matrix(equations, variables)
    require(matrix.rank() == 7, 'the tracefree cyclic commutant has exactly two real parameters')
    b, c, d, h = s.symbols('b c d h', real=True)
    normal = s.Matrix([[0, b, c], [c, 0, b], [b, c, 0]])
    zero(normal*P-P*normal, 'the full two-parameter gradient commutes with the proper cycle')
    n = s.ones(3, 1)/s.sqrt(3)
    S = (normal+normal.T)/2
    zero(S-(b+c)*(3*n*n.T-s.eye(3))/2, 'the strain is exactly uniaxial along the fixed axis')
    w = s.Matrix([normal[2, 1]-normal[1, 2], normal[0, 2]-normal[2, 0], normal[1, 0]-normal[0, 1]])
    zero(w-(c-b)*s.ones(3, 1), 'the physical curl has the same fixed axis')
    H = s.Matrix([[d, h, h], [h, d, h], [h, h, d]])
    hs = s.symbols('h0:6')
    generalH = s.Matrix([[hs[0], hs[1], hs[2]], [hs[1], hs[3], hs[4]], [hs[2], hs[4], hs[5]]])
    hmatrix, _ = s.linear_eq_to_matrix(list(generalH*P-P*generalH), hs)
    require(hmatrix.rank() == 4, 'the symmetric cyclic pressure commutant has exactly the stated two parameters')
    H0 = H-s.trace(H)*s.eye(3)/3
    zero(H0-2*h*(3*n*n.T-s.eye(3))/2, 'the full deviatoric pressure can be longitudinal without turning the core')
    return {'gradient_form': str(normal), 'full_pressure_form': str(H),
            'persistent_core_geometry': 'R=grad R=grad omega=grad S=0 wherever core curl is nonzero',
            'observation_is_an_invariant_open_neighborhood': False,
            'persistence_proof': 'analytic NS equivariance and uniqueness, not a finite-mode closure'}


def fixtures():
    U = normalize(seed(Q(1)))
    g = {f.ORIGIN: f.QQ_I.one}
    for _ in range(5):
        g = f.mul(g, sine((1, 1, 0)))
    W = [g, f.scale(-1, g), {}]
    V = add(W, add(rotate(W), rotate(rotate(W))))
    for field in (U, V):
        for a, b in zip(rotate(field), field):
            f.equal(a, b, 'the original field is properly cyclic equivariant')
        for a, b in zip(invert(field), scaled(Q(-1), field)):
            f.equal(a, b, 'the original velocity is odd')
    pressure_cross = f.tensor_pressure([[f.add(f.mul(U[i], V[j]), f.mul(V[i], U[j]))
                                        for j in range(3)] for i in range(3)])
    pressure_self = f.tensor_pressure(f.tensor(V, V))
    require(not f.tensor_pressure(f.tensor(U, U)), 'the original cyclic self pressure is zero')
    for pressure in (pressure_cross, pressure_self):
        f.equal(scalar_rotate(pressure), pressure, 'the complete pressure term is cyclic invariant')
    Hcross, Hself = hessian_at_corner(pressure_cross), hessian_at_corner(pressure_self)
    axis = s.ones(3, 1)/s.sqrt(3)
    projector = (3*axis*axis.T-s.eye(3))/2
    zero(Hcross+s.Rational(L)*projector, 'all shared linear pressure is retained')
    zero(Hself+s.Rational(M)*projector, 'the full parent-parent pressure is reinforcing and nonzero')
    reports = []
    for eps in (EPSILON, Q(1)):
        for sign in (1, -1):
            u = add(U, scaled(sign*eps, V))
            _, source, pressure, report = complete_strain_source(u)
            expected = f.add(f.scale(sign*eps, pressure_cross), f.scale(eps*eps, pressure_self))
            f.equal(pressure, expected, 'the actual canonical pressure includes both orders with the same parent phase')
            for a, b in zip(rotate(normalize(source)), normalize(source)):
                f.equal(a, b, 'the complete untruncated NS tangent has the actual cycle symmetry')
            for a, b in zip(invert(normalize(source)), scaled(Q(-1), normalize(source))):
                f.equal(a, b, 'the complete untruncated NS tangent retains odd parity')
            reports.append({'epsilon': str(eps), 'sign': sign,
                            'velocity_wavevectors': report['velocity_modes'],
                            'nonlinear_wavevectors': report['complete_nonlinear_modes'],
                            'velocity_component_coefficients': sum(len(entry) for entry in u),
                            'nonlinear_component_coefficients': sum(len(entry) for entry in source),
                            'pressure_modes': len(pressure),
                            'axial_pressure_at_core': str(-sign*eps*L-eps*eps*M)})
    return U, V, pressure_cross, pressure_self, reports


def maximum_and_feedback(U, V, cross, self_pressure):
    require(EPSILON <= Q(1, 120), 'both scalar-observer gradient bounds hold along interpolation')
    require(1320*EPSILON < Q(4, 9), 'the exact original global cubic maximum is unchanged')
    require(120*EPSILON+1800*EPSILON**2 < 1, 'the exact original global vorticity maximum is unchanged')
    require(Q(1, 2) < L < 1 and 0 < M < 1 and L+M > Q(3, 2),
            'the strong parent-parent term reverses the true stretching feedback')
    rates = []
    for signs in product((1, -1), repeat=3):
        for entry in V:
            for i in range(3):
                for j in range(3):
                    zero(value_at_corner(f.diff(f.diff(entry, i), j), signs),
                         'all original corner Hessians vanish, so the gradient observations have no omitted first derivatives')
        omega = s.Matrix([-signs[2], -signs[0], -signs[1]])
        alpha = signs[0]*signs[1]*signs[2]
        hc = omega.dot(hessian_at_corner(cross, signs)*omega)/3
        hs = omega.dot(hessian_at_corner(self_pressure, signs)*omega)/3
        rate = -alpha*(s.Rational(EPSILON)*hc+s.Rational(EPSILON)**2*hs)
        rates.append((signs, rate))
    origin = rates[0][1]
    for signs, rate in rates[1:]:
        require(origin > rate, 'the symmetry-fixed origin has the strictly largest cubic peak slope')
    zero(origin-s.Rational(L*EPSILON+M*EPSILON**2), 'the largest slope includes the parent-parent contribution')
    def half_translation(field):
        return f.clean({k: (-1 if sum(k) % 2 else 1)*c for k, c in field.items()})
    for a in U:
        f.equal(half_translation(a), f.scale(-1, a), 'the base changes sign under the common half translation')
    for a in V:
        f.equal(half_translation(a), a, 'every cyclic parent retains its phase under that same translation')
    return {'epsilon_for_exact_maxima': str(EPSILON),
            'original_global_vorticity_maximum': 'sqrt3 A',
            'original_global_cubic_maximum': '4sqrt3 A^3/3',
            'core_is_current_global_cubic_maximum': 'on an original short positive NS interval; proof analytic',
            'current_maximum_growth_sufficient': 'A>4nu/epsilon',
            'all_eight_initial_peak_slopes_over_2sqrt3A4': [str(rate) for _, rate in rates],
            'strong_parent_epsilon': 1,
            'strong_core_strain_rate': 'A^2(L+M-1)-nu A>0 for A>2nu',
            'strain_rate_with_parent_parent_term_omitted': 'A^2(L-1)-nu A<0',
            'same_original_resources_between_signs': 'all quadratic Sobolev norms and both scalar maxima, every epsilon',
            'maximum_values_at_epsilon_one': 'not identified; no current-maximum assertion in the strong case',
            'fine_price_or_full_datum_budget_refuted': False}


def full_pressure_return(U, V):
    axis = s.ones(3, 1)/s.sqrt(3)
    rows = []
    def axial_deviatoric(p):
        H = hessian_at_corner(p)
        return s.factor(axis.dot(H*axis)-s.trace(H)/3), H
    for eps in (EPSILON, Q(1), Q(-1)):
        u = add(U, scaled(eps, V))
        _, source, _, _ = complete_strain_source(u)
        source = normalize(source)
        laplacian = [f.lap(entry) for entry in u]
        def pressure_variation(v):
            return f.tensor_pressure([[f.add(f.mul(u[i], v[j]), f.mul(v[i], u[j]))
                                        for j in range(3)] for i in range(3)])
        pN, pD = pressure_variation(source), pressure_variation(laplacian)
        jN, HN = axial_deviatoric(pN)
        jD, HD = axial_deviatoric(pD)
        C = s.Rational(eps*L+eps*eps*M)
        zero(s.trace(HN)-(6-3*C), 'the changing trace is differentiated, not frozen at its initial zero value')
        zero(s.trace(HD), 'the retained viscous pressure variation has its actual trace')
        power_N, power_D = s.factor(C*C-jN), s.factor(2*C+jD)
        if eps == EPSILON:
            require(jN < -s.Rational(EPSILON) and 0 < jD < s.Rational(EPSILON),
                    'the original-record pressure reinforces at positive viscosity for sufficiently large finite amplitude')
            require(power_N > s.Rational(EPSILON) and power_D < 3*s.Rational(EPSILON),
                    'pressure production increases during the original-record interval')
            require(axis.dot(HN*axis) > 0, 'using the raw axial derivative would give the wrong small-parent feedback sign')
        elif eps == 1:
            require(-s.Rational(3, 5) < jN < -s.Rational(1, 2) and 13 < jD < 14,
                    'the strong pressure becomes more negative for A>32nu with full diffusion retained')
            require(power_N > s.Rational(11, 4) and power_D < 17,
                    'the entire positive pressure production reinforces too')
        else:
            require(jN > 0 and jD > 0 and power_N < 0 and power_D > 0,
                    'the opposite shared phase reverses the full pressure-history feedback')
        rows.append({'epsilon': str(eps), 'h_N_return': str(jN),
                     'h_diffusion_return': str(jD), 'trace_H_N': str(s.trace(HN)),
                     'pressure_production_N_coefficient': str(power_N),
                     'pressure_production_diffusion_loss_coefficient': str(power_D),
                     'pressure_N_wavevectors': len(pN), 'pressure_diffusion_wavevectors': len(pD)})
    return {'exact_cases': rows,
            'physical_pressure_rate': 'hprime=A^3 J_N+nu A^2 J_D',
            'physical_pressure_production_rate': 'Pprime=2sqrt3 A^5(C^2-J_N)-2sqrt3 nu A^4(2C+J_D)',
            'strong_actual_reinforcing_interval': 'epsilon=1,A>32nu: f,alpha,I,P increase while h becomes more negative; core geometry fixed',
            'original_current_maximum_case': 'epsilon=1/4096,A>4nu/epsilon: I is the current global maximum and pressure production reinforces; alpha initially decreases',
            'infinite_pressure_renewal_proved': False}


def main():
    U, V, cross, self_pressure, reports = fixtures()
    print(json.dumps({'exact_symmetry_classification': matrix_symmetry(),
                      'full_pressure_constants': {'L': str(L), 'M': str(M)},
                      'actual_complete_source_fixtures': reports,
                      'record_and_strong_feedback': maximum_and_feedback(U, V, cross, self_pressure),
                      'full_actual_pressure_feedback': full_pressure_return(U, V),
                      'PDE_symmetry_and_current_maximum_proofs': 'analytic, not new Lean certification',
                      'infinite_renewal_or_unforced_singularity_constructed': False,
                      'arbitrary_data_R3_and_T3_regularity': 'OPEN'}, indent=2, sort_keys=True))


if __name__ == '__main__':
    main()
