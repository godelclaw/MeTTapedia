"""Exact directional geometry and internally generated heat-covariance work.

The analytic identities and physical local interval are explained in README.md.
The finite-b sign is certified by rational Fourier moments with a uniform
geometric-series remainder. python-flint supplies exact polynomial arithmetic.
No quadrature sign, signed all-age return price or new Lean certification is
asserted. The complete coarse return has a separate analytic original price.
"""

import json
import math
from fractions import Fraction as Q

from flint import fmpq, fmpq_mpoly_ctx
import sympy as s

import pressure_history_source as f
from caloric_tangent_projection import normalize
from coercive_vorticity_forecast import add, mean, scaled
from critical_direction_action import cross, heated, sine
from current_spectrum_renewal import nonlinear
from cyclic_pressure_history import seed
from pressure_forecast_payment import require, zero
from strain_shape_history import complete_strain_source
from symmetric_record_geometry import maximum_certificate


CTX = fmpq_mpoly_ctx.get(('x', 'y', 'z'), ordering='lex')


def rational(value):
    return Q(str(value))


def heat_at(v, z):
    return [{k: c*z**sum(j*j for j in k) for k, c in a.items()} for a in v]


def tensor_divergence(tensor):
    return [f.add(*(f.diff(tensor[i][j], j) for j in range(3))) for i in range(3)]


def cosine(k):
    return {k: Q(1, 2), tuple(-j for j in k): Q(1, 2)}


def parseval(a):
    total = Q(0)
    for k, c in a.items():
        other = a.get(tuple(-j for j in k), f.ZERO)
        require(c.x == other.x and c.y == -other.y, 'the scalar Fourier field is real')
        total += rational(c.x)**2+rational(c.y)**2
    return total


def sqrt_upper(value):
    require(value >= 0, 'the squared Fourier norm is nonnegative')
    bound = math.isqrt((value.numerator+value.denominator-1)//value.denominator)+1
    require(bound*bound >= value, 'the L1 bound follows from exact Parseval and Cauchy')
    return Q(bound)


def polynomial(a):
    shift = tuple(-min(0, *[k[j] for k in a]) for j in range(3))
    real, imaginary = {}, {}
    for k, c in a.items():
        index = tuple(k[j]+shift[j] for j in range(3))
        if c.x:
            q = rational(c.x)
            real[index] = fmpq(q.numerator, q.denominator)
        if c.y:
            q = rational(c.y)
            imaginary[index] = fmpq(q.numerator, q.denominator)
    return (CTX.from_dict(real), CTX.from_dict(imaginary)), shift


def polynomial_product(a, b):
    return a[0]*b[0]-a[1]*b[1], a[0]*b[1]+a[1]*b[0]


def moment(a, power, shift):
    value = f.ZERO
    for k, c in a.items():
        index = tuple(shift[j]-k[j] for j in range(3))
        if min(index) >= 0:
            value += c*type(f.ZERO)(rational(power[0][index]), rational(power[1][index]))
    require(not value.y, 'every exact weighted Fourier mean is real')
    return rational(value.x)


def material_geometry():
    variables = s.symbols('b0:8')
    B = s.Matrix([[variables[0], variables[1], variables[2]],
                  [variables[3], variables[4], variables[5]],
                  [variables[6], variables[7], -variables[0]-variables[4]]])
    a, d = s.Matrix(s.symbols('a0:3')), s.Matrix(s.symbols('d0:3'))
    for entry in (B*a).cross(d)+a.cross(B*d)+B.T*a.cross(d):
        zero(s.expand(entry), 'the complete cross-product deformation uses trace B=0')
    fmag, b = s.symbols('f b', positive=True)
    S = (B+B.T)/2
    p = s.Matrix([s.Symbol('p0'), s.Symbol('p1'), 0])
    xi = s.Matrix([0, 0, 1])
    rotated = xi.cross(p)
    alpha = S[2, 2]
    zero(s.expand((fmag**2+b**2)*(-rotated.dot(S*rotated)-p.dot(S*p))
                  -fmag**2*alpha*p.dot(p)-b**2*alpha*p.dot(p)),
         'raw alpha*q cancels in the unregularized angular balance')
    df = s.symbols('df', real=True)
    dw = df*xi+fmag*p
    zero(s.expand(p.dot(dw.cross(xi))), 'the vorticity rotation part of the strain-gradient pairing vanishes')
    eta, deta = s.Matrix(s.symbols('eta0:3')), s.Matrix(s.symbols('deta0:3'))
    C = a.cross(d)
    zero(s.expand(C.dot(eta.cross(d)+a.cross(deta))
                  -eta.dot(d.cross(C))-deta.dot(C.cross(a))),
         'the exact variational stress keeps both derivative pairings')
    aligned_rate = s.symbols('alpha', real=True)
    aligned = s.diag(-aligned_rate/2, -aligned_rate/2, aligned_rate)
    ps = [s.Matrix([s.Symbol('p'+str(j)+'0'), s.Symbol('p'+str(j)+'1'), 0]) for j in range(3)]
    deformation = sum(v.dot(aligned*v) for v in ps)
    deformation -= sum(aligned[k, j]*ps[j].dot(ps[k]) for j in range(3) for k in range(3))
    zero(s.expand(deformation+s.Rational(3, 2)*aligned_rate*ps[2].dot(ps[2])),
         'aligned extension depletes the axial-gradient deformation component; the strain gradient is retained')
    return {'cross_product_law': 'material C_j=-B^T C_j-sum_k B_kj C_k+omega cross (partial_j B)omega',
            'raw_alpha_q_coefficient': 'b^2/(|omega|^2+b^2); zero at b=0',
            'aligned_deformation_component': '-(3/2)alpha|partial_axis xi|^2; strain-gradient and covariance terms remain',
            'unpaid_terms': 'direction deformation, gradient-index deformation, strain gradient, exact heat covariance'}


def covariance_equation(u):
    us = heated(u)
    tau = [[f.add(heated([f.mul(u[i], u[j])])[0], f.scale(-1, f.mul(us[i], us[j])))
            for j in range(3)] for i in range(3)]
    for i in range(3):
        for j in range(3):
            left = f.clean({k: (sum(a*a for a in k[:3])-k[3])*c for k, c in tau[i][j].items()})
            right = f.scale(2, f.add(*(f.mul(f.diff(us[i], ell), f.diff(us[j], ell))
                                     for ell in range(3))))
            f.equal(left, right, 'the exact Gaussian covariance heat equation retains every output')
    return {'identity': '(partial_s-nu Delta)tau_s=2nu sum_j partial_j u_s tensor partial_j u_s',
            'positive_semidefinite': 'analytic Gaussian Jensen identity; no floating eigenvalue test',
            'trace_price': 'int tr tau_s=E(u)-E(H_su)<=E(u)',
            'curl_defect': 'H_s curl N(u)-curl N(H_su)=-curl div tau_s'}


def coarse_return_contract():
    sigma, nu = s.symbols('sigma nu', positive=True)
    p1 = s.Rational(1, 3)+s.Rational(9, 4)
    p2 = s.Rational(1, 3)+s.Rational(5, 2)+1
    zero(p1-s.Rational(31, 12), 'the complete curl source uses three heat derivatives in L2')
    zero(p2-s.Rational(23, 6), 'the denominator derivative retains its full heat loss')
    for exponent in (p1, p2):
        integral = (nu*sigma)**(1-exponent)/(nu*(exponent-1))
        zero(s.simplify(s.diff(integral, sigma)+(nu*sigma)**(-exponent)),
             'the coarse return retains the exact infinite heat-age integral')
    zero(s.Rational(4, 3)/(p1-1)-s.Rational(16, 19), 'the first price retains its complete coefficient')
    zero(s.Rational(8, 3)/(p2-1)-s.Rational(16, 17), 'the regularizer price retains its complete coefficient')
    zero(-2-s.Rational(7, 6)+s.Rational(19, 6), 'the whole-space coarse price scales with its original cutoff')
    zero(-2-2-s.Rational(5, 3)+s.Rational(17, 3), 'the threshold-dependent price has the same scaling')
    return {'all_prefix_original_covariance_trace_price': 'integral_0^S integral tr tau_sigma <=min(H,sigma)E0',
            'all_prefix_complete_coarse_return_price':
                '(16H/nu)[(K3/19)E0^(7/6)(nu sigma)^(-19/12)+(K2/(17b))E0^(5/3)(nu sigma)^(-17/6)]',
            'scope': 'arbitrary smooth unforced R3 and fixed T3; every prefix S<=H; fixed ORIGINAL sigma>0,b>0',
            'physical_source': 'H_s curl N(u)=-curl div H_s(u tensor u); no L1 bound on the Leray projection assumed',
            'proof_kind': 'analytic heat-kernel and exact NS energy estimates; scalar exponents checked here',
            'unpaid_fine_return': 'integral_0^S integral_0^sigma DQ_b[H_s curl N(u(t))] ds dt',
            'limit_sigma_to_zero_justified': False}


def datum():
    U = normalize(seed(Q(1)))
    NU = normalize(nonlinear(U))
    triangle = [sine((0, 1, 0)), {}, f.add(sine((1, 0, 0)), f.scale(Q(-1, 4), sine((1, 1, 0))))]
    return add(U, scaled(Q(-1, 4), NU), scaled(Q(2), triangle)), U, NU, triangle


def point_certificate(u, U, NU, triangle):
    _, N, _, initial = complete_strain_source(u)
    z, b = Q(1, 2), Q(2)
    us = heat_at(u, z)
    _, Ns, _, filtered = complete_strain_source(us)
    for a, c in zip(normalize(N), normalize(nonlinear(u))):
        f.equal(a, c, 'the entire original canonical NS source agrees')
    for a, c in zip(normalize(Ns), normalize(nonlinear(us))):
        f.equal(a, c, 'the entire resolved canonical NS source agrees')
    w = f.curl(us)
    B, local_eta = f.jac(us), f.curl(Ns)
    for j in range(3):
        dw = [f.diff(a, j) for a in w]
        Cj = cross(w, dw)
        direct = add(cross(local_eta, dw), cross(w, [f.diff(a, j) for a in local_eta]),
                     [f.adv(us, a) for a in Cj])
        right = add(scaled(Q(-1), f.matvec(list(map(list, zip(*B))), Cj)),
                    scaled(Q(-1), [f.add(*(f.mul(B[k][j], cross(w, [f.diff(a, k) for a in w])[i])
                                             for k in range(3))) for i in range(3)]),
                    cross(w, f.matvec([[f.diff(a, j) for a in row] for row in B], w)))
        for a, c in zip(direct, right):
            f.equal(a, c, 'the full resolved material tensor law retains the gradient transport term')
    eta = add(heat_at(f.curl(N), z), scaled(Q(-1), f.curl(Ns)))
    tau = [[f.add(heat_at([f.mul(u[i], u[j])], z)[0], f.scale(-1, f.mul(us[i], us[j])))
            for j in range(3)] for i in range(3)]
    for a, c in zip(eta, f.curl(scaled(Q(-1), tensor_divergence(tau)))):
        f.equal(a, c, 'the force is the actual internal covariance curl, not an independent force')
    zero(mean(f.trace(tau))-(mean(f.dot(u, u))-mean(f.dot(us, us))),
         'the full covariance trace has its exact energy price')

    # The reused all-epsilon SOS gives the same norm for the minus-translation.
    maximum_certificate(U, NU)
    plus = add(heat_at(U, z), scaled(Q(1, 4), heat_at(NU, z)))
    minus = add(heat_at(U, z), scaled(Q(-1, 4), heat_at(NU, z)))
    for a, c in zip(plus, minus):
        shifted = f.clean({k: (-1 if sum(k) % 2 else 1)*v for k, v in a.items()})
        f.equal(c, f.scale(-1, shifted), 'the heated minus family has the same global SOS cap')
    cyc_cap, tri_cap = Q(39, 40), Q(61, 40)
    require(3*z*z*(1+z/4)**2 == Q(243, 256), 'the reused SOS has the stated heat-age parameters')
    triangle_curl = f.curl(heat_at(triangle, z))
    expected_triangle = [f.scale(-z*z/4, cosine((1, 1, 0))),
                         f.add(f.scale(-z, cosine((1, 0, 0))), f.scale(z*z/4, cosine((1, 1, 0)))),
                         f.scale(-z, cosine((0, 1, 0)))]
    for a, c in zip(triangle_curl, expected_triangle):
        f.equal(a, c, 'the triangular sup bound uses its exact complete heated curl')
    require(4*((z*z/4)**2+(z+z*z/4)**2+z*z) == Q(73, 32),
            'the component triangle inequalities bound twice the heated triangular curl')
    require(cyc_cap**2 >= Q(243, 256), 'the full cyclic heated curl has its rational uniform cap')
    require(tri_cap**2 >= Q(73, 32), 'twice the full triangular heated curl has its rational uniform cap')
    require(cyc_cap+tri_cap == Q(5, 2), 'the entire mixed curl is uniformly bounded by 5/2')
    require([rational(f.evaluate(a)) for a in w] == [Q(-9, 16), Q(-21, 16), Q(-23, 16)],
            'the actual filtered field already visits the high-vorticity side of b=2')
    require(Q(1051, 256) > b*b, 'the threshold is exceeded at the stated point')

    C = [cross(w, [f.diff(a, j) for a in w]) for j in range(3)]
    DC = [add(cross(eta, [f.diff(a, j) for a in w]), cross(w, [f.diff(a, j) for a in eta]))
          for j in range(3)]
    c = f.add(*(f.dot(a, a) for a in C))
    h = f.add(*(f.dot(a, d) for a, d in zip(C, DC)))
    k = f.dot(w, eta)
    q, kc = f.dot(w, w), f.mul(k, c)
    H, K = sqrt_upper(parseval(h)), sqrt_upper(parseval(kc))
    center, A = Q(25, 8), Q(57, 8)
    rho = center/A
    centered = f.add(q, {f.ORIGIN: type(f.ZERO)(-center, 0)})
    base, shift = polynomial(centered)
    power = (CTX.constant(1), CTX.constant(0))
    I1 = I2 = Q(0)
    for degree in range(12):
        exponent = tuple(degree*j for j in shift)
        I1 += (-1)**degree*moment(h, power, exponent)/A**(degree+1)
        I2 += (degree+1)*(-1)**degree*moment(kc, power, exponent)/A**(degree+2)
        if degree < 11:
            power = polynomial_product(power, base)
    err1 = rho**12/(A*(1-rho))
    err2 = rho**12*(13-12*rho)/(A*A*(1-rho)**2)
    value, error = 2*(I1-I2), 2*(H*err1+K*err2)
    require(value-error > Q(3, 1000), 'the COMPLETE finite-b covariance variation is strictly positive')
    require(value+error < Q(7, 2000), 'the full analytic remainder has a rational outward upper bound')
    require(mean(c) > 0, 'the directional cost is genuinely nonzero, so its 2/3-power has the same variation sign')
    omega = f.curl(u)
    g = rational(mean(f.dot(omega, f.matvec(f.jac(u), omega))))
    Pal = rational(mean(f.add(*(f.mul(f.diff(a, j), f.diff(a, j)) for a in omega for j in range(3)))))
    require(g == Q(3, 16), 'the same actual original datum has positive stretching')
    require(Pal == Q(159, 16), 'the enstrophy growth condition retains every viscous mode')
    amplitude, nu = s.symbols('A nu', positive=True)
    zero(2*amplitude**3*s.Rational(g)-2*nu*amplitude**2*s.Rational(Pal)
         -s.Rational(3, 8)*amplitude**2*(amplitude-53*nu),
         'positive-viscosity enstrophy growth holds for every A>53nu')
    return {'heat_age': 's=log(2)/nu', 'original_b': str(b),
            'pointwise_vorticity_squared_at_origin': '1051/256 > b^2',
            'uniform_filtered_vorticity_upper': '5/2', 'geometric_series_ratio': str(rho),
            'exact_series_degree': 11, 'H_L1_cap': str(H), 'KC_L1_cap': str(K),
            'full_dD_covariance_lower': str(value-error), 'full_dD_covariance_upper': str(value+error),
            'outward_bracket': ['3/1000', '7/2000'],
            'original_stretching': str(g), 'original_Pal': str(Pal),
            'original_energy': str(mean(f.dot(u, u))),
            'actual_enstrophy_growth': 'u0=A a, original b=2A, every A>53nu',
            'covariance_cost_scaling': 'dD scales A^3; dQ scales A^(7/3)',
            'initial_full_NS': initial, 'resolved_full_NS': filtered,
            'scope': 'analytic actual NS local interval, one auxiliary heat age; prepared data, not arbitrary renewal',
            'signed_all_age_covariance_return_certified': False}


def main():
    u, U, NU, triangle = datum()
    print(json.dumps({'material_geometry': material_geometry(),
                      'known_Gaussian_covariance_identity': covariance_equation(u),
                      'complete_coarse_history_payment': coarse_return_contract(),
                      'finite_b_actual_coupled_test': point_certificate(u, U, NU, triangle),
                      'universal_heat_age_covariance_damping': False,
                      'arbitrary_data_R3_and_T3_regularity': 'OPEN',
                      'new_Lean_certification': False}, indent=2, sort_keys=True))


if __name__ == '__main__':
    main()
