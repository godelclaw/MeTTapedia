#!/usr/bin/env python3
"""Generated circular parents, retained curl covariance and a Nash--Fisher price.

Exact full Fourier coefficients, phase averages and universal scalar constants
are checked here. Uniform actual NS/covariance remainders, the functional
inequality and all-history payment are analytic in README.md, not certified by
executing this program. The arbitrary-history identification remains open.
"""

import json
import math
from fractions import Fraction as Q

import sympy as s

from material_vorticity_covariance import inner, zero, zero_matrix
from solenoidal_geometric_cost import add, eqv, f, harmonic, pm, projection


def require(condition, label):
    if not condition:
        raise ArithmeticError(label)


def real(value):
    value = f.QQ_I.convert(value)
    require(not value.y, 'a real exact observation acquired an imaginary part')
    return Q(str(value.x))


def circular_curl_coefficients():
    x, y, z, theta = s.symbols('x y z theta', real=True)
    A, K = s.symbols('A K', positive=True)
    envelope = s.Function('f')(x, y, z)
    coordinates = (x, y, z)
    def derivative(a, j):
        return s.diff(a, coordinates[j])+(K*s.diff(a, theta) if j == 2 else 0)
    def curl(a):
        return s.Matrix([derivative(a[2], 1)-derivative(a[1], 2),
                         derivative(a[0], 2)-derivative(a[2], 0),
                         derivative(a[1], 0)-derivative(a[0], 1)])
    average = lambda a: s.integrate(s.expand(a), (theta, -s.pi, s.pi))/(2*s.pi)
    P = s.diag(1, 1, 0)
    gradient = s.Matrix([s.diff(envelope, y), -s.diff(envelope, x), 0])
    e3 = s.eye(3)[:, 2]
    for helicity in (-1, 1):
        potential = (A/K)*envelope*s.Matrix([s.cos(theta), helicity*s.sin(theta), 0])
        u, w = curl(potential), curl(curl(potential))
        zero(sum(derivative(u[j], j) for j in range(3)),
             'the modulated circular velocity is an exact curl, not an approximate solenoidal field')
        expected_first = helicity*envelope*(gradient*e3.T+e3*gradient.T)/2
        for i in range(3):
            for j in range(i, 3):
                covariance = s.expand(average(w[i]*w[j])/(A*A*K*K))
                zero(covariance.coeff(K, 0)-envelope**2*P[i, j]/2,
                     'the full leading material covariance')
                zero(covariance.coeff(K, -1)-expected_first[i, j],
                     'the retained order-1/K curl cross-covariance')
                stress = s.expand(average(u[i]*u[j])/(A*A))
                zero(stress.coeff(K, 0)-envelope**2*P[i, j]/2,
                     'the original high-layer Reynolds stress has the same joint profile')
        raw = s.Matrix([sum(u[j]*derivative(u[i], j) for j in range(3))
                        for i in range(3)])
        for value in raw:
            zero(s.expand(value).coeff(K, 1),
                 'there is no K-sized high self-advection after solenoidal completion')
        slow = s.Matrix([s.diff(envelope**2, x), s.diff(envelope**2, y), 0])
        for i in range(3):
            zero(s.expand(average(raw[i])).coeff(K, 0)-A*A*slow[i]/2,
                 'the entire leading low source is the divergence of the retained stress')
    return {
        'exact_datum': 'u0_K=curl[(A/K)f(x,y,z)(cos(Kz),sigma sin(Kz),0)], sigma=+/-1',
        'leading_stress_and_covariance': '(f^2/2)diag(1,1,0), after their respective A^2 and A^2 K^2 normalizations',
        'first_curl_covariance': '-sigma/4 [(J grad_h f^2) tensor e3+e3 tensor (J grad_h f^2)], J(a,b)=(-b,a)',
        'helicity_effect': 'reverses the cross-covariance, preserves its diffusion cost and leading generated work',
        'scope': 'all smooth envelopes at the coefficient level; actual uniform PDE limits are analytic',
    }


def envelopes():
    c = lambda k: harmonic(k, 'cos')
    xz = f.mul(c((1, 0, 0)), c((0, 0, 1)))
    xyz = f.mul(xz, c((0, 1, 0)))
    return [(name, f.add({(0, 0, 0): Q(1)}, f.scale(Q(1, 4), chi)))
            for name, chi in [('xz', xz), ('xyz', xyz)]]


def full_parent_and_parity():
    from cyclic_pressure_history import velocity_time_jets
    rows, spectra = [], {}
    for label, envelope in envelopes():
        g = f.mul(envelope, envelope)
        G = [f.scale(-Q(1, 4), row)
             for row in projection([f.diff(g, 0), f.diff(g, 1), {}])]
        pair = real(pm.mean(f.mul(g, f.add(f.diff(G[0], 0), f.diff(G[1], 1)))))
        ZG = real(pm.mean(f.dot(f.curl(G), f.curl(G))))
        S, zg_symbol, by_rate = Q(0), Q(0), {}
        for k, value in g.items():
            if k == (0, 0, 0):
                continue
            kh2, k2 = k[0]**2+k[1]**2, sum(c*c for c in k)
            square = real(value*g.get(tuple(-c for c in k), f.ZERO))
            term = Q(kh2*k[2]**2, k2)*square
            S += term
            zg_symbol += Q(kh2*k[2]**2, 16)*square
            if term:
                by_rate[k2] = by_rate.get(k2, Q(0))+term
        require(4*pair == S and ZG == zg_symbol,
                'literal canonical pressure and curl must agree with both complete symbols')
        require(pair > 0, 'the generated-parent work is strictly positive for mixed envelopes')
        spectra[label] = {'S_at_zero': str(S), 'Z_G_at_zero': str(ZG),
                          'S_heat_spectrum': {str(k): str(v) for k, v in sorted(by_rate.items())}}
        for helicity in (-1, 1):
            for K in (9, 13):
                potential = [f.scale(Q(1, K), f.mul(envelope, harmonic((0, 0, K), 'cos'))),
                             f.scale(Q(helicity, K), f.mul(envelope, harmonic((0, 0, K)))), {}]
                u, w = f.curl(potential), f.curl(f.curl(potential))
                f.equal(pm.divergence(u), {}, 'the complete finite datum is divergence free')
                C0 = f.tensor(w, w)
                for i in range(3):
                    C0[i][i] = f.add(C0[i][i], {(0, 0, 0): Q(1)})
                A = f.jac(u)
                support = set()
                for i in range(3):
                    for j in range(3):
                        source = f.add(f.scale(-1, f.adv(u, C0[i][j])),
                                       *(f.mul(A[i][ell], C0[ell][j]) for ell in range(3)),
                                       *(f.mul(C0[i][ell], A[j][ell]) for ell in range(3)))
                        require(not any(abs(k[2]) <= 3 for k in source),
                                'the first material operator must retain its odd fast carrier, not create a low term')
                        support.update(source)
                jets, pressures = velocity_time_jets(u, Q(1), 1)
                actual_curl = f.curl(jets[1])
                expected = add([f.lap(row) for row in w],
                               [f.scale(-1, f.adv(u, row)) for row in w],
                               f.matvec(A, w))
                eqv(actual_curl, expected,
                    'the exact actual NS pressure jet keeps every generated mode')
                rows.append({'envelope': label, 'sigma': helicity, 'K': K,
                             'pressure_modes': len(pressures[0]),
                             'first_material_source_modes': len(support)})
    return {'complete_fixtures': rows, 'generated_pressure_spectra': spectra,
            'trust': 'all finite modes and jets exact; parity plus the full analytic operator estimate justify the actual positive-time limit'}


def full_shape_cost():
    g, A, eps, r = s.symbols('g A eps r', positive=True)
    P, e3 = s.diag(1, 1, 0), s.eye(3)[:, 2]
    q = s.Matrix(s.symbols('q0:2', real=True))
    Jq = s.Matrix([-q[1], q[0], 0])
    # This is a two-term expansion, not a standalone positive covariance.
    T = g*P/4-eps*g*(Jq*e3.T+e3*Jq.T)/8
    shape = T/s.trace(T)-s.eye(3)/3
    Q0 = P/2-s.eye(3)/3
    zero_matrix(shape-Q0+eps*(Jq*e3.T+e3*Jq.T)/4,
                'normalization retains the initial curl cross-covariance')
    H = s.Matrix(3, 2, s.symbols('H0:6', real=True))
    cost = 0
    for j in range(3):
        JH = s.Matrix([-H[j, 1], H[j, 0], 0])
        derivative = -eps*(JH*e3.T+e3*JH.T)/4
        cost += inner(derivative, derivative)
    zero((A*A/eps**2)*(g/2)*cost-A*A*g*inner(H, H)/16,
         'the complete leading shape diffusion has coefficient one-sixteenth')
    T0 = r*P
    D = T0-s.trace(T0)*s.eye(3)/3
    Phi = s.trace(T0)+inner(D, D)/(2*s.trace(T0))
    zero(Phi-13*s.trace(T0)/12, 'the rank-two scalar stock')
    DPhi = (s.Rational(5, 6)-inner(T0, T0)/(2*s.trace(T0)**2))*s.eye(3)+T0/s.trace(T0)
    zero_matrix(T0*DPhi-13*r*P/12, 'the complete rank-two reaction observer')
    return {
        'actual_covariance_limit': 'C/(A^2 K^2)=(g_t/2)P_h-sigma/(4K)[(J grad_h g_t) tensor e3+e3 tensor (J grad_h g_t)]+O_Cm(K^-2)',
        'full_shape_limit': 'd_shape ->(A^2/16) integral g_t |grad grad_h log g_t|^2',
        'physical_diffusion': 'd_physical=O(K^-4) at fixed positive times; it is retained',
        'generated_work': 'Pi_generated ->(13 A^4/96) S(g_t)',
        'stock_and_physical_resource': 'J/K^2 ->(13 A^2/24)mu; K^4 Z ->A^4 Z_G; Z0/K^2 ->A^2 mu',
        'scope': 'uniform actual PDE limit on each prescribed [tau,H], tau>0; original covariance is never reset',
    }


def finite_amplitude_positive_return():
    eta, A = Q(1, 4), 128
    m, M = (1-eta)**2, (1+eta)**2
    grad, second = 2*eta*(1+eta), 2*eta**2+2*eta*(1+eta)
    I_upper = 2*M*(6*second**2)/m**2+2*M*(3*grad**2)*(2*grad**2)/m**4
    exp2_upper = sum((Q(2**j, math.factorial(j)) for j in range(6)), Q(0))
    exp2_upper += Q(2**6, math.factorial(6))/(1-Q(2, 7))
    require(exp2_upper < 8, 'the positive exponential series must justify exp(-2)>1/8')
    S_lower = eta**2/24
    require(S_lower == Q(1, 384) and I_upper == Q(135400, 2187),
            'all envelope gradient and Hessian bounds must be retained')
    margin = Q(13*A**4, 96)*S_lower-Q(A*A, 16)*I_upper
    require(margin > 0, 'the actual generated return must exceed both complete diffusion accounts')
    return {
        'actual_example': 'f=1+(1/4)cos x cos y cos z, A=128 fixed, all sufficiently large K',
        'prescribed_interval': '[1/4,1/3], nu=H=1',
        'S_lower': str(S_lower), 'I_upper': str(I_upper),
        'strict_limit_margin_Pi_generated_minus_d': str(margin),
        'conclusion': 'Pi_generated>d throughout the interval for all sufficiently large K, on an actual global unforced NS history',
        'not_concluded': 'no failure of the cumulative original-data budget is implied; all earlier negative expenditure and original stock remain',
    }


def uniform_nash_fisher_price():
    # The function-space proof is analytic; these are its exact constants.
    fibre, nash = 1040, 125
    C0 = nash*16*16*fibre*fibre
    CZ = 2**35
    require(C0 == 34611200000, 'the two-dimensional and vertical constants are combined once')
    C_R3 = 8*8**2*16
    require(C_R3 == 8192 and Q(169, 243)*C_R3 < CZ,
            'the whole-space Fourier/Nash constants have the same physical price')
    require(Q(169, 243)*C0 < CZ,
            'the original-enstrophy price must exceed the proved universal Young constant')
    x = s.symbols('x', nonnegative=True)
    zero(s.Rational(4, 27)*x**3-x+1-(x+3)*(2*x-3)**2/27,
         'the all-amplitude price is a positive polynomial, not a fitted future ratio')
    coefficient = Q(4, 27)*Q(13, 96)**3/(Q(1, 32)**2*Q(13, 24))
    require(coefficient == Q(169, 243), 'the stock, diffusion and original Z0 coefficients match')
    return {
        'universal_field_inequality': 'S(g)^3<=C0 (integral g)^2 I(g)^2 Z_G(g), every smooth positive periodic g',
        'definitions': 'S=||partial_z grad_h (-Delta)^(-1/2)g||2^2, I=integral g|grad grad_h log g|^2, Z_G=||curl[-P grad_h g/4]||2^2',
        'C0': C0, 'C_Z': CZ,
        'whole_space_C0': C_R3,
        'whole_space_scope': 'positive smooth decaying g with finite displayed integrals and vanishing integration-by-parts boundary flux; this is a field inequality, not identification with every R3 NS history',
        'analytic_proof': '2D logarithmic Hessian coercivity and Fourier interpolation on each horizontal fibre; Hilbert-valued 1D zero-mean Nash in z; exact Young inequality',
        'uniform_first_return_payment': '(13 A^4/96)S <= (A^2/32)I+C_Z (13 A^8/24)mu^2 Z_G, every finite A',
        'physical_meaning': 'in the identified SINGLE-polarization first-return limit, Pi_generated<=d/2+C_Z Z0*Z*J; original energy pays the last term',
        'viscosity_scaling': 'the corresponding original coefficient is C_Z Z0/nu^3, with energy factor exp(C_Z Z0 E/(2nu^4))',
        'essential_identification': 'the generated pressure and carried covariance share the same profile g; this relation is not assumed for arbitrary later histories',
        'trust': 'universal functional and PDE proofs analytic; exact constants and finite coefficients checked here; no new Lean physical theorem',
    }


def unseeded_perspective_and_tested_price():
    r, eps, nu = s.symbols('r eps nu', positive=True)
    d0, d1, d01, d02, d12 = s.symbols('d0 d1 d01 d02 d12', real=True)
    D = s.Matrix([[d0, d01, d02], [d01, d1, d12], [d02, d12, -d0-d1]])
    T = r*s.eye(3)/3+D
    a = r+eps
    DPhi = (1-inner(D, D)/(2*a*a))*s.eye(3)+D/a
    G = s.Matrix(3, 3, s.symbols('g0:9', real=True))
    direction = G+G.T
    e = s.symbols('e', real=True)
    def phi(M):
        tr = s.trace(M)
        dev = M-tr*s.eye(3)/3
        return tr+inner(dev, dev)/(2*(tr+eps))
    zero(s.diff(phi(T+e*direction), e).subs(e, 0)-inner(DPhi, direction),
         'the perspective regularization changes no original covariance or physical input')
    x = s.symbols('x', real=True)
    R = s.Function('r')(x)
    dd = [s.Function('d'+str(j))(x) for j in range(5)]
    Dx = s.Matrix([[dd[0], dd[2], dd[3]], [dd[2], dd[1], dd[4]],
                   [dd[3], dd[4], -dd[0]-dd[1]]])
    ax = R+eps
    Phi = R+inner(Dx, Dx)/(2*ax)
    product = (-nu*s.diff(Phi, x, 2)
               +nu*(1-inner(Dx, Dx)/(2*ax**2))*s.diff(R, x, 2)
               +nu*inner(Dx, s.diff(Dx, x, 2))/ax)
    shape = s.diff(Dx, x)-Dx*s.diff(R, x)/ax
    zero(product+nu*inner(shape, shape)/ax,
         'the complete regularized perspective has nonnegative shape diffusion')
    ratio = s.symbols('ratio', nonnegative=True)
    zero(1-ratio/3-ratio**2/3-s.Rational(1, 3)
         -(1-ratio)*(ratio+2)/3,
         'the PSD lower bound D Phi_eps>=I/3 uses only 0<=r/(r+eps)<=1')
    E, Z, Z0, J, diss, Pi_h, Pi_g, heat, Hbank, Ah = s.symbols(
        'E Z Z0 J d Pi_h Pi_g heat Hbank Ah', real=True)
    kappa = 2**36*Z0/nu**3
    weight = s.exp(Hbank-Ah+kappa*E/(2*nu))
    rate = s.diff(weight, E)*(-2*nu*Z)*J+s.diff(weight, Ah)*heat*J
    rate += weight*(Pi_h+Pi_g-diss)
    zero(rate-weight*(Pi_g-diss-kappa*Z*J+Pi_h-heat*J),
         'the explicit original-enstrophy candidate retains the entire physical defect')
    h, b, root = s.symbols('h b root', nonnegative=True)
    zero(h*root*b-b*b/4-h*h*root*root+(b/2-h*root)**2,
         'large original heat velocity is priced by its integral square, not assumed small')
    zero(root**3*b-b*b/4-root**6+(b/2-root**3)**2,
         'the actual nonlinear heat remainder retains its cubic defect')
    return {
        'original_law': 'm0=u0 deterministic, C0=omega0 tensor omega0; no auxiliary seed is added',
        'regularization': 'Phi_eps=r+|D|^2/[2(r+eps)], Phi_eps(0)=0; this changes the observer, not the fluid or covariance',
        'bounds': '0<=Phi_eps<=4r/3, I/3<=D Phi_eps<=5I/3; physical and shape diffusion nonnegative',
        'whole_space_and_periodic_stock': 'limit eps->0 gives the same Phi, J0=4Z0/3, J>=4Z/3 and the physical balance on every supplied smooth prefix',
        'trust': 'L1 covariance construction, positive-time trace positivity, cutoffs and initial-time limiting argument are analytic; no new Lean bridge',
        'tested_coarse_price': 'kappa_star=2^36 Z0/nu^3; R=exp[A_h(H)-A_h(t)+kappa_star E(t)/(2nu)]J',
        'refuted_payment_inequality': 'Pi_generated<=d/2+kappa_star ZJ fails in the opposite-helicity mixture below; the conditional implication from it remains algebraically valid',
        'not_refuted': 'the cumulative original-data bound, a record-region argument or global regularity; later positive defects do not erase prior negative expenditure',
        'not_identified': 'the scalar-profile Nash--Fisher estimate requires a curvature cost that can cancel in the merged covariance',
        'history_caution': 'positive later defects do not refute a cumulative reserve without retaining all prior negative expenditure; a record-region bound needs a separate physical proof',
    }


def opposite_helicity_and_resolved_repair():
    x, y, z, theta = s.symbols('x y z theta', real=True)
    A, K = s.symbols('A K', positive=True)
    envelope = s.Function('f')(x, y, z)
    coordinates = (x, y, z)
    def derivative(a, j):
        return s.diff(a, coordinates[j])+(K*s.diff(a, theta) if j == 2 else 0)
    def curl(v):
        return s.Matrix([derivative(v[2], 1)-derivative(v[1], 2),
                         derivative(v[0], 2)-derivative(v[2], 0),
                         derivative(v[1], 0)-derivative(v[0], 1)])
    potential = (A/K)*envelope*s.Matrix([s.cos(theta), s.sin(theta), 0])
    potential += (A/(27*K))*envelope*s.Matrix([s.cos(9*theta), -s.sin(9*theta), 0])
    u, w = curl(potential), curl(curl(potential))
    def average_pair(a, b):
        a, b = s.expand(a), s.expand(b)
        return s.expand(sum((a.coeff(s.cos(n*theta))*b.coeff(s.cos(n*theta))
                             +a.coeff(s.sin(n*theta))*b.coeff(s.sin(n*theta)))/2
                            for n in (1, 9)))
    a, b, c = Q(10), Q(730, 729), Q(10, 9)
    for i in range(3):
        for j in range(3):
            value = s.expand(average_pair(w[i], w[j])/(A*A*K*K))
            expected = 5*envelope**2 if i == j and i < 2 else 0
            zero(value.coeff(K, 0)-expected, 'both polarizations remain in the leading covariance')
            zero(value.coeff(K, -1), 'opposite helicities cancel every low first curl-covariance coefficient')
    require(1-Q(1, 3)**2*9 == 0, 'the initial polarization charge cancels before the history starts')
    require(a == 1+Q(1, 3)**2*9**2 and b == 1+Q(1, 3)**2/Q(9**2),
            'covariance and generated parent have different viscous weights')
    label, actual_envelope = envelopes()[1]
    K0 = 9
    pieces = []
    for n, amplitude, sigma in [(1, Q(1), 1), (9, Q(1, 3), -1)]:
        pot = [f.scale(amplitude/Q(n*K0), f.mul(actual_envelope, harmonic((0, 0, n*K0), 'cos'))),
               f.scale(sigma*amplitude/Q(n*K0), f.mul(actual_envelope, harmonic((0, 0, n*K0)))), {}]
        pieces.append(f.curl(pot))
    full = add(*pieces)
    f.equal(pm.divergence(full), {}, 'the full opposite-helicity datum is solenoidal')
    full_curl = f.curl(full)
    C = f.tensor(full_curl, full_curl)
    diagonal_sum = [[f.add(*(f.mul(f.curl(piece)[i], f.curl(piece)[j])
                           for piece in pieces)) for j in range(3)] for i in range(3)]
    require(any(f.add(C[i][j], f.scale(-1, diagonal_sum[i][j]))
                for i in range(3) for j in range(3)),
            'joint cross-covariances are nonzero and must not be silently removed')
    Agrad = f.jac(full)
    for i in range(3):
        for j in range(3):
            source = f.add(f.scale(-1, f.adv(full, C[i][j])),
                           *(f.mul(Agrad[i][ell], C[ell][j]) for ell in range(3)),
                           *(f.mul(C[i][ell], Agrad[j][ell]) for ell in range(3)))
            require(not any(abs(k[2]) <= 3 for k in source),
                    'the full joint first material operator retains odd carrier parity')
    from cyclic_pressure_history import velocity_time_jets
    jets, pressures = velocity_time_jets(full, Q(1), 1)
    expected = add([f.lap(row) for row in full_curl],
                   [f.scale(-1, f.adv(full, row)) for row in full_curl],
                   f.matvec(Agrad, full_curl))
    eqv(f.curl(jets[1]), expected, 'the full mixed-pressure NS tangent has no missing cross interaction')
    amplitude, mu, tested_C = Q(1, 4096), Q(129, 128), 2**36
    price_fraction = 3*tested_C*amplitude**4*a*b*mu**2
    require(price_fraction < 1,
            'the explicit actual family refutes the proposed original-Z0 coarse pointwise price')
    chi = a*b/c**2
    require(chi == Q(73, 9) and chi >= 1, 'the original spectral spread is retained in resolved payment')
    p, q, aa = s.symbols('p q aa', positive=True)
    zero((p+q*aa**2)*(p+q/aa**2)-(p+q)**2-p*q*(aa-1/aa)**2,
         'the spectral-spread cost is the exact Cauchy--Schwarz remainder')
    scalar = Q(4, 27)*Q(13, 96)**3/(Q(1, 32)**2*Q(13, 24))
    require(scalar == Q(169, 243), 'the resolved all-amplitude price uses the same universal scalar law')
    return {
        'actual_mixture': 'u0=curl[(A/K)f(cosKz,sinKz,0)+(A/(27K))f(cos9Kz,-sin9Kz,0)]',
        'joint_cross_terms': 'retained in the full NS jet and all nine covariance source entries; not independent component evolutions',
        'mixed_fixture_pressure_modes': len(pressures[0]),
        'initial_moments': {'covariance_weight_a': str(a), 'parent_weight_b': str(b), 'kinetic_weight_c': str(c), 'net_first_curl_charge': '0'},
        'actual_positive_time_limits': 'C/(A^2 K^2)=(a/2)g P_h+O_Cm(K^-2); d_shape=O(K^-2), d_physical=O(K^-4); Pi_g->(13 A^4 a b/96)S(g)>0',
        'refuted_assertion': 'no universal C makes Pi_g<=d/2+C Z0 Z J valid for this merged stock on every actual unforced history',
        'explicit_C_2pow36_witness': {'A': str(amplitude), 'upper_price_fraction': str(price_fraction), 'interval': '[1/4,1/3], f=1+cos x cos y cos z/4, all sufficiently large K'},
        'why_any_C_fails': 'choose fixed A small before the future, then K large; the positive work is order A^4, while Z0 Z J is order A^8 and the coarse diffusion tends to zero',
        'not_refuted': 'the universal spatial inequality, the integrated original-data reserve, a record-region argument, or global regularity',
        'resolved_repair': 'retain each original covector m_alpha under the SAME actual u and Brownian flow, all cross blocks C_alpha_beta, and J_res=sum Phi((C_alpha_alpha+omega_alpha tensor omega_alpha)/2)',
        'genuine_reconstruction': 'sum omega_alpha=omega; for N components Z<=N sum||omega_alpha||2^2<=3N J_res/4; labels are never reset',
        'restored_diffusion_limit': 'd_res,shape->(A^2 c/16)I(g); the nonnegative component physical diffusion is retained; opposite polarization labels no longer cancel this cost',
        'uniform_resolved_first_return_price': 'Pi_res<=d_res/2+C_Z chi*(Z0 Z J_res)_limit, all finite amplitudes and shared positive envelopes; chi=a b/c^2 is original',
        'pair_chi': str(chi),
        'family': 'any finite collection of distinct odd carriers, either helicity and arbitrary fixed phases; a=sum w n^2, b=sum w/n^2, c=sum w, chi=a b/c^2',
        'OPEN_bridge': 'later component means can cancel while their separate energies grow; only the full cross-block sum is the physical energy, and its complete history must be paid',
        'trust': 'finite coefficients and constants exact; uniform actual PDE and resolved-history conclusions analytic, not new Lean theorems',
    }


def two_original_helicity_channels():
    k = s.Matrix([s.symbols('p', real=True), 0, s.symbols('m', positive=True)])
    p, m = k[0], k[2]
    n2 = k.dot(k)
    n = s.sqrt(n2)
    cross = s.Matrix([[0, -m, 0], [m, 0, -p], [0, p, 0]])
    P = s.eye(3)-k*k.T/n2
    H = s.I*cross/n
    plus, minus = (P+H)/2, (P-H)/2
    zero_matrix(plus*plus-plus, 'the positive initial helicity projector')
    zero_matrix(minus*minus-minus, 'the negative initial helicity projector')
    zero_matrix(plus*minus, 'the initial channels are genuinely orthogonal')
    zero_matrix(plus+minus-P, 'the exact original physical reconstruction')
    for sigma in (-1, 1):
        carrier = s.Matrix([1, s.I*sigma, 0])
        velocity = s.I*cross*carrier
        wrong = (P-sigma*H)*velocity/2
        zero((wrong.conjugate().T*wrong)[0]-(n-m)**2/2,
             'the initial wrong-helicity velocity is quadratically small in the slow tilt')
    zero(n-m-p*p/(n+m), 'the exact slow-tilt denominator, with no omitted first-order channel')
    # These are finite tests of the moment formula, not the Holder proof.
    rows = []
    for bands in [[(1, Q(1), 1), (9, Q(1, 9), -1)],
                  [(1, Q(1), 1), (3, Q(2), 1), (9, Q(1, 9), -1)],
                  [(1, Q(1), 1), (5, Q(1, 4), -1), (7, Q(3), 1), (11, Q(2, 9), -1)]]:
        a = sum(w*n*n for n, w, sigma in bands)
        b = sum(w/Q(n*n) for n, w, sigma in bands)
        c = sum(w for n, w, sigma in bands)
        effective = Q(0)
        for sigma in (-1, 1):
            mass = sum(w*n*n for n, w, sign in bands if sign == sigma)
            charge = sum(w*n for n, w, sign in bands if sign == sigma)
            if mass:
                effective += charge*charge/mass
        chi = a*b/c**2
        require(effective >= c/chi and a*b/effective**2 <= chi**3,
                'two original helicity labels retain a finite uniform spectral-spread price')
        rows.append({'bands': len(bands), 'chi': str(chi),
                     'retained_curvature': str(effective),
                     'needed_spread_factor': str(a*b/effective**2)})
    return {
        'original_decomposition': 'u0_plus/minus=(P +/- curl(-Delta)^(-1/2))u0/2; defined once at original time',
        'all_prefix_identification': 'transport both original covectors with the SAME actual u and Brownian flow; sum their means reconstructs u and sum their curls reconstructs omega',
        'not_decimated': 'both channels and every cross interaction remain; the labels do not assert later instantaneous helicity purity',
        'block_state': 'omega_plus,omega_minus,C_alpha_beta=E(z_alpha tensor z_beta); all four blocks carried without reset',
        'exact_block_evolution': 'L_u C_alpha_beta=A C_alpha_beta+C_alpha_beta A^T; L_u omega_alpha=A omega_alpha',
        'resolved_stock': 'J_res=sum_alpha Phi((C_alpha_alpha+omega_alpha tensor omega_alpha)/2); J_res0=4Z0/3 and Z<=3J_res/2',
        'component_energy_bill': '(1/2)E_alpha_prime+nu||grad v_alpha||2^2=-integral v_alpha^T S(u)v_alpha; only the sum including cross terms is the physical energy',
        'two_channel_first_return_price': 'lim Pi_res,g <=(1/2)liminf d_res+C_Z chi^3 lim(Z0 Z J_res), all finite shared-envelope odd-carrier families and all finite amplitudes',
        'spread_proof': 'd_eff=sum_sigma H_sigma^2/a_sigma >=(sum w n)^2/a >=c^3/(a b)=c/chi; Holder gives c^3<=(sum w n)^2 b',
        'finite_moment_fixtures': rows,
        'original_finite_spread': 'chi0=(alpha E0+Z0)<u0,(alpha-Delta)^(-1)u0>/E0^2, alpha=1/(nu H); 1<=chi0<=1+nu H Z0/E0, zero datum separate',
        'identified_family_limit': 'chi0->a b/c^2; exact initial helicity projectors change only order-1/K^2 covariance terms, preserving the curvature price',
        'tested_and_refuted_general_price': 'Pi_res,g<=d_res/2+(2^36 chi0^3 Z0/nu^3) Z J_res is refuted by the three-profile one-sign family; the shared-envelope first-return law remains valid',
        'conditional_continuation_bound': 'Z(t)<=2Z0 exp[A_h(H)+2^35 chi0^3 Z0 E0/nu^4] if that every-prefix physical price is proved',
        'next_obligation': 'retain current helicity creation, the projector/transport defect and signed cross-block energy; do not replace physical Z by separate component accounts or reset labels',
        'trust': 'projector and moment coefficients exact; all-prefix covector identification and actual first-return transfer analytic, not new Lean certification',
    }


def actual_cross_energy_fixture():
    p = harmonic((3, 0, 0), 'cos')
    q = harmonic((0, 4, 0), 'cos')
    r = harmonic((3, 4, 0))
    U = [f.scale(-4, r), f.add(p, f.scale(3, r)), f.add(q, f.scale(-1, r))]
    f.equal(pm.divergence(U), {}, 'the exact component-energy datum is solenoidal')
    def channel(u, sign):
        w = f.curl(u)
        result = []
        for i in range(3):
            row = {}
            for k, value in w[i].items():
                norm = math.isqrt(sum(c*c for c in k))
                require(norm*norm == sum(c*c for c in k),
                        'the 3-4-5 helical fixture has exact rational curl eigenvalues')
                row[k] = sign*value/norm
            result.append(f.scale(Q(1, 2), f.add(u[i], row)))
        return result
    labels = [channel(U, sign) for sign in (-1, 1)]
    eqv(add(*labels), U, 'two original exact helicity channels reconstruct the physical datum')
    require(pm.mean(f.dot(*labels)) == 0, 'the original helicity energies are orthogonal')
    lam = Q(4096)
    u = [f.scale(lam, row) for row in U]
    v = [[f.scale(lam, row) for row in label] for label in labels]
    A = f.jac(u)
    S = [[f.scale(Q(1, 2), f.add(A[i][j], A[j][i])) for j in range(3)] for i in range(3)]
    directions = []
    for a in v:
        lie = [f.add(f.adv(u, a[i]), *(f.mul(A[j][i], a[j]) for j in range(3)))
               for i in range(3)]
        directions.append(add([f.lap(row) for row in a],
                              [f.scale(-1, row) for row in projection(lie)]))
    from cyclic_pressure_history import velocity_time_jets
    jets, pressures = velocity_time_jets(u, Q(1), 1)
    eqv(add(*directions), jets[1],
        'common actual covector evolution reconstructs the complete NS tangent, including pressure')
    diagonal = []
    for i in range(2):
        for j in range(2):
            rate = real(pm.mean(f.add(f.dot(directions[i], v[j]), f.dot(v[i], directions[j]))))
            gradient = real(pm.mean(f.dot(f.curl(v[i]), f.curl(v[j]))))
            work = real(pm.mean(f.dot(v[i], f.matvec(S, v[j]))))
            require(rate/2+gradient == -work, 'every signed cross-energy bill is retained')
            if i == j:
                require(rate > 0 and work == -Q(3, 40)*lam**3,
                        'both original helicity-channel energies initially grow')
                diagonal.append(str(rate))
    physical_rate = real(2*pm.mean(f.dot(u, jets[1])))
    require(physical_rate == -675*lam**2 < 0,
            'the physical unforced kinetic energy decreases while both channels grow')
    return {
        'actual_datum': '4096*(-4 sin(3x+4y),cos(3x)+3 sin(3x+4y),cos(4y)-sin(3x+4y)), nu=1',
        'initial_labels': 'exact positive and negative Fourier helicity projections, orthogonal at the original time',
        'component_energy_rates': diagonal,
        'physical_energy_rate': str(physical_rate),
        'full_pressure_modes': len(pressures[0]),
        'scope': 'exact actual NS and transported-channel initial derivatives; smooth local existence gives a genuine short-time sign interval, analytically',
        'refuted_shortcut': 'the two original channel energies cannot be treated as independently decreasing physical reserves',
        'not_concluded': 'no infinite renewal or failure of an original-data joint reserve is constructed',
    }


def three_profile_one_sign_obstruction():
    C = harmonic((1, 1, 1), 'cos')
    S = harmonic((1, 1, 1))
    bands = [(1, Q(3), C), (5, Q(3), S), (9, Q(2), C)]
    moment = lambda power: f.add(*(f.scale(amp*amp*Q(n)**power, f.mul(env, env))
                                   for n, amp, env in bands))
    charge, covariance, parent, kinetic = (moment(j) for j in (1, 2, -2, 0))
    double = harmonic((2, 2, 2), 'cos')
    f.equal(charge, {(0, 0, 0): Q(45)},
            'same-sign original profiles have exactly flat first curl charge')
    f.equal(covariance, f.add({(0, 0, 0): Q(279)}, f.scale(54, double)),
            'the complete enstrophy profile remains spatially variable')
    f.equal(parent, f.add({(0, 0, 0): Q(9527, 2025)}, f.scale(Q(8798, 2025), double)),
            'the complete viscous parent profile varies in the same direction')
    G = [f.scale(-Q(1, 4), row)
         for row in projection([f.diff(parent, 0), f.diff(parent, 1), {}])]
    Sab = real(4*pm.mean(f.mul(covariance, f.add(f.diff(G[0], 0), f.diff(G[1], 1)))))
    ZG = real(pm.mean(f.dot(f.curl(G), f.curl(G))))
    mu, E, Y = (real(pm.mean(row)) for row in (covariance, kinetic, parent))
    chi = mu*Y/(E*E)
    require((Sab, ZG, mu, E, Y, chi) ==
            (Q(70384, 225), Q(77404804, 4100625), Q(279), Q(11),
             Q(9527, 2025), Q(295337, 27225)),
            'all same-sign covariance, parent and initial spectral moments are retained')
    K = 9
    pieces = []
    for n, amp, env in bands:
        pot = [f.scale(amp/Q(n*K), f.mul(env, harmonic((0, 0, n*K), 'cos'))),
               f.scale(amp/Q(n*K), f.mul(env, harmonic((0, 0, n*K)))), {}]
        pieces.append(f.curl(pot))
    u = add(*pieces)
    f.equal(pm.divergence(u), {}, 'the full three-profile datum is exactly divergence free')
    w = f.curl(u)
    covariance_full, A = f.tensor(w, w), f.jac(u)
    for i in range(3):
        for j in range(3):
            source = f.add(f.scale(-1, f.adv(u, covariance_full[i][j])),
                           *(f.mul(A[i][ell], covariance_full[ell][j]) for ell in range(3)),
                           *(f.mul(covariance_full[i][ell], A[j][ell]) for ell in range(3)))
            require(not any(abs(k[2]) <= 3 for k in source),
                    'every three-profile material source retains its odd carrier parity')
    from cyclic_pressure_history import velocity_time_jets
    jets, pressures = velocity_time_jets(u, Q(1), 1)
    expected = add([f.lap(row) for row in w],
                   [f.scale(-1, f.adv(u, row)) for row in w], f.matvec(A, w))
    eqv(f.curl(jets[1]), expected, 'the actual three-profile NS pressure jet has no dropped parent')
    W = [{}, harmonic((1, 0, 0), 'cos'), harmonic((1, 0, 0))]
    eqv(f.curl(W), [f.scale(-1, row) for row in W],
        'the independent weak mode has the same exact dominant helicity')
    u3 = add(u, [f.scale(Q(1, K**6), row) for row in W])
    modes = set().union(*(set(row) for row in u3))
    independent = [(1, 1, K+1), (-1, -1, K-1), (1, 0, 0)]
    require(all(k in modes for k in independent) and s.Matrix(independent).det() != 0,
            'the weak extension removes the translation symmetry and spans all three spatial directions')
    jets3, pressures3 = velocity_time_jets(u3, Q(1), 1)
    w3 = f.curl(u3)
    expected3 = add([f.lap(row) for row in w3],
                    [f.scale(-1, f.adv(u3, row)) for row in w3], f.matvec(f.jac(u3), w3))
    eqv(f.curl(jets3[1]), expected3,
        'the genuine three-coordinate extension retains all full NS pressure and cross interactions')
    amplitude = Q(1, 2**20)
    price_fraction = 4*(2**36)*chi**3*amplitude**4*mu**2*ZG/Sab
    require(price_fraction < Q(1, 100000),
            'the actual one-sign family refutes even the two-label spectral-spread pointwise price')
    return {
        'actual_unprojected_datum': 'curl sum_j[(A_j/(n_j K))f_j(cos(n_j Kz),sin(n_j Kz),0)], (n,A_j/A,f_j)=(1,3,cos phi),(5,3,sin phi),(9,2,cos phi), phi=x+y+z',
        'same_sign_projection': 'apply the exact original common dominant-helicity projector; its O(K^-2) velocity correction preserves all displayed leading stress and covariance coefficients',
        'charge': 'sum n_j (A_j/A)^2 f_j^2=45, so the entire order-1/K slow curl covariance vanishes',
        'covariance_profile': 'a_t=279+54 exp(-12t)cos(2phi)',
        'parent_profile': 'b_t=9527/2025+(8798/2025)exp(-12t)cos(2phi)',
        'positive_source_pair_at_zero': str(Sab), 'physical_parent_Z_at_zero': str(ZG),
        'original_spread_limit': str(chi), 'full_fixture_pressure_modes': len(pressures[0]),
        'genuine_three_coordinate_extension': 'add A*K^-6*(0,cos x,sin x) before the exact dominant-helicity projection; the independent mode already has that sign, preserves all leading limits and is not externally driven',
        'three_coordinate_fixture_pressure_modes': len(pressures3[0]),
        'actual_limits': 'Pi_g->(13 A^4/96)<a_t,L b_t>>0; d_shape=O(K^-2), d_physical=O(K^-4); Z0 ZJ->(13 A^8/24)(integral a)^2 Z_G(b_t)',
        'explicit_counterexample': {'A': str(amplitude), 'tested_C': 2**36, 'limit_price_fraction': str(price_fraction), 'interval': '[1/16,1/12], all sufficiently large K'},
        'refuted_assertion': 'Pi_res,g<=d_res/2+(C chi0^3 Z0/nu^3)Z J_res has no universal C, even for exactly one-sign original helicity',
        'why_frozen_two_labels_fail': 'the other initial material channel is identically zero; full NS creates current opposite helicity inside the nonzero original label',
        'precise_scope': 'the shared-envelope family law and universal field inequality survive; their identification with general multi-profile histories fails',
        'not_refuted': 'a cumulative original-data bound, other full-data reserves, or unforced regularity; these examples are globally regular',
        'next_physical_quantity': 'current helicity creation and its full signed history, with the fixed-projector/transport commutator retained',
        'trust': 'complete finite coefficients exact; pure-helicity projection comparison, uniform full PDE remainders and the actual interval result analytic',
    }


if __name__ == '__main__':
    print(json.dumps({
        'circular_curl_coefficients': circular_curl_coefficients(),
        'full_parent_and_parity': full_parent_and_parity(),
        'complete_shape_cost': full_shape_cost(),
        'actual_positive_generated_return': finite_amplitude_positive_return(),
        'uniform_nash_fisher_price': uniform_nash_fisher_price(),
        'unseeded_stock_and_rejected_price': unseeded_perspective_and_tested_price(),
        'opposite_helicity_and_resolved_repair': opposite_helicity_and_resolved_repair(),
        'two_original_helicity_channels': two_original_helicity_channels(),
        'actual_cross_energy_fixture': actual_cross_energy_fixture(),
        'three_profile_one_sign_obstruction': three_profile_one_sign_obstruction(),
        'status': 'uniform spatial and shared-envelope family prices analytic; merged and frozen-two-label pointwise transfers refuted by actual unforced histories; current-helicity creation history OPEN',
    }, indent=2, sort_keys=True))
