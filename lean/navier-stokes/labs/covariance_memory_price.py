#!/usr/bin/env python3
"""Exact coefficients for old material covariance and original heat-strain payment.

The full unforced PDE family, uniform Wiener remainders and all-prefix payment
identities are analytic in README.md. These fixtures retain every finite Fourier
output and pressure projection; they do not integrate a truncated NS system or
certify a PDE counterexample by executing Python. General renewal payment is open.
"""

import json

import sympy as s

from material_vorticity_covariance import inner, zero, zero_matrix
from solenoidal_geometric_cost import Q, add, eqv, f, harmonic, pm, projection


def symbolic_high_layer():
    x, y, z = s.symbols('x y z', real=True)
    K, A, eta, q = s.symbols('K A eta q', positive=True)
    coordinates = (x, y, z)
    envelope = 1+eta*q*s.cos(x)*s.cos(y)
    v = s.Matrix([0, A*envelope*s.cos(K*z),
                  -A*s.diff(envelope, y)*s.sin(K*z)/K])
    div = sum(s.diff(v[j], coordinates[j]) for j in range(3))
    zero(div, 'the modulated high layer is exactly incompressible')
    expected = s.Matrix([
        0, A*A*envelope*s.diff(envelope, y),
        A*A*(s.diff(envelope, y)**2-envelope*s.diff(envelope, y, 2))
        *s.sin(K*z)*s.cos(K*z)/K])
    zero_matrix(v.jacobian(coordinates)*v-expected,
                'the entire high self-advection cancels its apparent K-sized part')
    curl = s.Matrix([s.diff(v[2], y)-s.diff(v[1], z),
                     -s.diff(v[2], x), s.diff(v[1], x)])
    zero_matrix(curl-s.Matrix([
        A*(K*envelope-s.diff(envelope, y, 2)/K)*s.sin(K*z),
        A*s.diff(envelope, x, y)*s.sin(K*z)/K,
        A*s.diff(envelope, x)*s.cos(K*z)]),
        'the full initial curl includes both smaller transverse components')
    t = s.symbols('t', nonnegative=True)
    heat_v = s.exp(-K*K*t)*v.subs(q, s.exp(-2*t))
    zero_matrix(s.diff(heat_v, t)-sum(
        (s.diff(heat_v, c, 2) for c in coordinates), s.zeros(3, 1)),
        'the modulated layer has its exact full heat evolution')
    return {
        'datum': 'v_K=curl[(A/K)(1+eta cos x cos y)sin(Kz)e1]',
        'full_self_advection':
            '(0,A^2 f f_y,(A^2/K)(f_y^2-f f_yy)sin(Kz)cos(Kz))',
        'heat_profile':
            'exp(-K^2 t) v_K with f replaced by 1+eta exp(-2t)cos x cos y',
        'meaning': 'no K-sized high self-force; pressure projection is retained separately',
    }


def all_fourier_outputs():
    chi = f.mul(harmonic((1, 0, 0), 'cos'), harmonic((0, 1, 0), 'cos'))
    envelope = f.add({(0, 0, 0): Q(1)}, f.scale(Q(1)/4, chi))
    L = [f.mul(harmonic((1, 0, 0)), harmonic((0, 1, 0), 'cos')),
         f.scale(-1, f.mul(harmonic((1, 0, 0), 'cos'), harmonic((0, 1, 0)))), {}]
    # This is the actual projected nonlinear term, including its pressure.
    eqv(projection([f.adv(L, row) for row in L]), [{}, {}, {}],
        'the slow Taylor--Green parent is an exact unforced heat solution')
    if pm.mean(f.dot(f.curl(L), f.curl(L))) != 1:
        raise ArithmeticError('the complete slow parent enstrophy must be exactly one')
    pressure_rows = []
    from cyclic_pressure_history import velocity_time_jets
    for K in (3, 5, 11):
        v = [{}, f.mul(envelope, harmonic((0, 0, K), 'cos')),
             f.scale(Q(-1)/K, f.mul(f.diff(envelope, 1), harmonic((0, 0, K))))]
        f.equal(pm.divergence(v), {}, 'every complete finite datum is solenoidal')
        raw = [f.adv(v, row) for row in v]
        low = [{k: a for k, a in row.items() if k[2] == 0} for row in raw]
        expected_low = [{}, f.mul(envelope, f.diff(envelope, 1)), {}]
        eqv(low, expected_low, 'all low high-layer outputs, before pressure projection')
        projected = projection(raw)
        projected_low = [{k: a for k, a in row.items() if k[2] == 0}
                         for row in projected]
        eqv(projected_low, projection(expected_low),
            'the full Leray pressure projection commutes with the exact low observation')
        if not any(projected_low[0]):
            raise ArithmeticError('the generated horizontal parent must not be dropped')
        u0 = add(v, [f.scale(Q(1)/K, row) for row in L])
        jets, pressures = velocity_time_jets(u0, Q(1), 1)
        w, w1 = f.curl(u0), f.curl(jets[1])
        expected = add([f.lap(row) for row in w],
                       [f.scale(-1, f.adv(u0, row)) for row in w],
                       f.matvec(f.jac(u0), w))
        eqv(w1, expected, 'the actual full NS tangent, including all generated outputs')
        pressure_rows.append({'K': K, 'pressure_modes': len(pressures[0]),
                              'raw_output_modes': len(set().union(*(set(row) for row in raw))),
                              'actual_velocity_tangent_modes':
                                  len(set().union(*(set(row) for row in jets[1])))})
    # A sign on the projected generated parent is genuinely favorable at leading order.
    g = f.mul(envelope, envelope)
    generated = [f.scale(-Q(1)/4, row)
                 for row in projection([{}, f.diff(g, 1), {}])]
    paired = pm.mean(f.mul(g, f.diff(generated[0], 0)))
    literal_sum = -sum(
        Q(k[0]**2*k[1]**2, 4*sum(c*c for c in k))*a*g.get(tuple(-c for c in k), f.ZERO)
        for k, a in g.items() if k != (0, 0, 0))
    if paired-literal_sum != f.ZERO:
        raise ArithmeticError('the complete leading generated-parent return loses its signed pressure')
    if not paired < 0:
        raise ArithmeticError('the generated return in this fixture is strictly depleting')
    return {'fixtures': pressure_rows,
            'leading_generated_parent_pair': str(paired),
            'scope': 'full finite coefficients and actual NS tangents, not a finite-mode evolution',
            'leading_return_limit': 'the full PDE asymptotic identification is analytic; later returns are not ordered'}


def memory_asymptotic_coefficients():
    x, y, t = s.symbols('x y t', real=True)
    eta, A, K = s.symbols('eta A K', positive=True)
    chi = s.cos(x)*s.cos(y)
    f0 = 1+eta*chi
    mean = lambda a: s.integrate(s.integrate(s.expand_trig(a), (x, -s.pi, s.pi)),
                                 (y, -s.pi, s.pi))/(4*s.pi*s.pi)
    zero(mean(f0*f0)-(1+eta*eta/4), 'the complete original envelope square')
    zero(mean(f0*f0*chi)-eta/2, 'the retained shared phase with the slow parent')
    r = s.symbols('r', positive=True)
    T = s.diag(r, 0, 0)
    D = T-r*s.eye(3)/3
    S = s.diag(1, -1, 0)
    phi = r+inner(D, D)/(2*r)
    production = ((s.Rational(8, 3)-inner(D, D)/r**2)*inner(S, D)
                  +2*inner(S, D*D)/r)
    zero(phi-4*r/3, 'the leading retained tensor stock')
    zero(production-8*r/3, 'the exact leading physical strain coefficient')
    leading_Pi = A*A*eta*K*s.exp(-4*t)/3
    leading_J = A*A*K*K*(1+eta*eta/4)/3
    leading_Z = s.exp(-4*t)/(K*K)
    zero(leading_Pi/(leading_Z*leading_J)-eta*K/(1+eta*eta/4),
         'the unpriced old-memory work is linear in K relative to ZJ')
    return {
        'actual_family': 'u0_K=v_K+(1/K)L, eta=1/4, fixed sufficiently small A>0, nu=H=1',
        'original_state': 'C0=curl(u0_K) tensor curl(u0_K)+I; no restart',
        'analytic_uniform_limits_at_fixed_positive_time': {
            'velocity': 'u_K=(1/K)exp(-2t)L+O_Cm(K^-2)',
            'covariance': 'C_K/(A^2 K^2)=(1/2)H_t(f0^2)e1 tensor e1+O_C2(K^-1)',
            'stock': 'J_K=(A^2 K^2/3)(1+eta^2/4)+O(K)',
            'enstrophy': 'Z_K=K^-2 exp(-4t)+O(K^-3)',
            'signed_production': 'Pi_K=(A^2 eta K/3)exp(-4t)+O(1)',
            'diffusion': 'd_physical=O(K^-2), d_shape=O(1)',
        },
        'failed_price': 'no universal C_D makes Pi<=d/2+C_D kappa_data ZJ for the previously specified kappa_data',
        'reason': 'kappa_data=2+M0+sqrt(Omega0)=O(sqrt K), while the required ratio is of order K',
        'not_refuted': 'other full-initial-data coefficients, an integrated signed price, the corrected heat prepayment, or unforced regularity',
        'physical_scope': 'actual globally regular small-Wiener solutions; old auxiliary covariance, not a singular fluid history',
        'trust': 'leading coefficients exact; uniform full NS and covariance remainder arguments are analytic',
    }


def original_heat_payment():
    r = s.symbols('r', positive=True)
    a, b, c, d, e = s.symbols('a b c d e', real=True)
    D = s.Matrix([[a, c, d], [c, b, e], [d, e, -a-b]])
    T = r*s.eye(3)/3+D
    Phi = r+inner(D, D)/(2*r)
    DPhi = (s.Rational(5, 6)-inner(T, T)/(2*r*r))*s.eye(3)+T/r
    zero(s.trace(T*DPhi)-Phi, 'Euler homogeneity charges the complete heat strain once')
    zero_matrix(T*DPhi-DPhi*T, 'the commuting positive matrix has a genuine trace payment')
    ah, kappa, E, J, Z, diss, Pi_h, Pi_g = s.symbols(
        'ah kappa E J Z diss Pi_h Pi_g', real=True)
    nu = s.symbols('nu', positive=True)
    Hbank, spent = s.symbols('Hbank spent', real=True)
    weight = s.exp(Hbank-spent+kappa*E/(2*nu))
    rate = (s.diff(weight, spent)*ah*J+s.diff(weight, E)*(-2*nu*Z)*J
            +weight*(Pi_h+Pi_g-diss))
    zero(rate-weight*(Pi_g-diss-kappa*Z*J+Pi_h-ah*J),
         'the original heat bill and spent physical energy are retained in one history')
    rate0 = s.diff(s.exp(Hbank-spent)*J, spent)*ah
    rate0 += s.exp(Hbank-spent)*(Pi_h+Pi_g-diss)
    zero(rate0-s.exp(Hbank-spent)*(Pi_g-diss+Pi_h-ah*J),
         'the integrated generated-history consumer needs no pointwise price')
    lam, H = s.symbols('lambda H', positive=True)
    multiplier = 2*(1-s.exp(-nu*lam*lam*H))/(nu*lam)
    zero(s.integrate(2*lam*s.exp(-nu*lam*lam*s.Symbol('t')),
                     (s.Symbol('t'), 0, H))-multiplier,
         'the finite original Fourier heat-strain payment')
    return {
        'actual_split': 'h=exp(nu t Delta)u0, r_gen=u-h; retain u in the complete stochastic covariance equation',
        'all_amplitude_all_prefix_result':
            '|Pi_heat|<=a_h(t)J, a_h=2||sym grad h||_op,infinity; no future fluid norm enters a_h',
        'original_allowance':
            'A_h(H)<=2 sum_(k!=0)|u0hat(k)|(1-exp(-nu |k|^2 H))/(nu |k|)<infinity for smooth periodic u0',
        'pointwise_conditional_consumer':
            'R=exp(A_h(H)-A_h(t)+kappa_init E/(2nu))J; Pi_gen<=d/2+kappa_init ZJ implies Rprime<=-weight*d/2',
        'integrated_conditional_consumer':
            'if integral_0^t exp(-A_h(s))(Pi_gen-d/2)ds<=B_gen(original data), then Z(t)<=3exp(A_h(H))(J0+B_gen)/4',
        'actual_generated_dynamics':
            'r_gen,t-nu Delta r_gen=-P((u.grad)u), r_gen(0)=0; all pressure, phases and parents remain',
        'adversarial_family_payment':
            'A_h(H)=O(K^-1); full actual integral |Pi_gen|=O(1) by sup J=O(K^2) and integral ||grad r_gen||_infinity=O(K^-2)',
        'OPEN': 'an original-data price for complete generated strain on arbitrary mutually renewing histories, and the whole-space initialization/adapters',
        'filters': 'a forced or averaged evolution retains its curl residual; the generated remainder still contains full NS under rescaling',
        'scope': 'analytic physical tensor payment and conditional consumers; no new Lean theorem or arbitrary-data closure',
    }


if __name__ == '__main__':
    print(json.dumps({
        'symbolic_high_layer': symbolic_high_layer(),
        'full_fourier_coefficients': all_fourier_outputs(),
        'actual_old_memory_price': memory_asymptotic_coefficients(),
        'original_heat_strain_payment': original_heat_payment(),
        'status': 'specified initial-scale price refuted analytically; original heat strain paid; arbitrary generated renewal OPEN',
    }, indent=2, sort_keys=True))
