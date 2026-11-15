"""Fast preparation of a later self-stretching NS interval.

Exact Fourier and scalar checks support the analytic PDE construction.
The finite Picard comparison retains its complete residual; it is not
an autonomous Galerkin evolution or a new Lean certificate.
"""
import json
import sympy as s
import mixed_parent_action as f
import freeflight_critical as fc
from generated_curl_critical import inner


def seed():
    return f.vadd(f.vscale(2, f.harmonic((1, 1, 1), (1, -1, 0))),
                  f.harmonic((1, 0, 0), (0, -1, 0), True),
                  f.vscale(2, f.harmonic((1, -1, 1), (-1, -1, 0))))


def coefficient_norm(v):
    return sum(abs(s.re(a))+abs(s.im(a)) for row in v for a in row.values())


def generated_target():
    A = seed()
    f.physical(A)
    f.need(not A[2], 'all initial carrier polarizations are transverse')
    V, pressure = f.source(A)
    xi = f.curl(V)
    I = inner(xi, fc.mv(fc.grad(V), xi))
    Z, D = f.energy(xi), f.energy(xi, 1)
    f.zero(I-s.Rational(40, 3), 'complete generated field has positive signed self work')
    f.zero(Z-136, 'complete generated curl energy')
    f.zero(D-1048, 'complete generated curl diffusion')
    Mxi = coefficient_norm(xi)
    MG = sum(coefficient_norm([f.dx(row, j)]) for row in V for j in range(3))
    x = Mxi*Mxi*MG*Z/(2*I)
    delta = 1+x
    f.need(delta*delta >= x, 'original smoothing pays the complete weight remainder')
    nu = s.symbols('nu', positive=True)
    amplitude = 4*nu*D/I
    f.zero(amplitude*I/2-nu*D-amplitude*I/4,
           'the later self work exceeds FULL viscosity, not just half')
    return {'I': str(I), 'Z': str(Z), 'D': str(D),
            'source_modes': len(set().union(*(a.keys() for a in V))),
            'pressure_modes': len(pressure), 'delta_base': str(delta),
            'target_amplitude': str(amplitude),
            'actual_target': 'B=lambda N(A), delta_B=lambda delta_base',
            'positive_margin': '(3/(2sqrt(delta_base))) lambda^(5/2) I/4',
            'scope': 'weighted work lower bound and PDE continuity analytic'}


def exact_low_preparation():
    A = seed()
    V, _ = f.source(A)
    checks = []
    for n in (16, 32):
        cos = f.harmonic((0, 0, n), (1, 0, 0))[0]
        U = [f.scale(n, f.times(cos, row)) for row in A]
        f.physical(U)
        f.zero(f.energy(U)-s.Rational(17, 4)*n*n,
               'the preparation is paid by original energy, not a free parent')
        N, _ = f.source(U)
        low = [{k: a for k, a in row.items() if abs(k[2]) <= 2} for row in N]
        f.exact(low, f.vscale(s.Rational(n*n, 2), V),
                'every low source coefficient retains the complete pressure projection')
        f.need(all(abs(k[2]) >= n-1 for row in U for k in row),
               'there is no original slow velocity mode')
        Q = s.Matrix([2, 0, 2+2*n])
        ex = s.Matrix([1, 0, 0])
        expected = s.I*n*n*(ex-Q*Q.dot(ex)/Q.dot(Q))
        for j in range(3):
            f.zero(N[j].get(tuple(Q), 0)-expected[j],
                   'complete even-carrier source for the actual generated peak')
        checks.append(n)
    # Every opposite-carrier pair has a fixed output. Keep its full heat rate.
    n = s.symbols('n', positive=True)
    keys = set().union(*(row.keys() for row in A))
    packet = [{}, {}, {}]
    for k in keys:
        uk = s.Matrix([row.get(k, 0)/2 for row in A])
        for ell in keys:
            ul = s.Matrix([row.get(ell, 0)/2 for row in A])
            q = tuple(k[j]+ell[j] for j in range(3))
            if not any(q):
                continue
            Q = s.Matrix(q)
            for sign in (-1, 1):
                K = s.Matrix([k[0], k[1], k[2]+sign*n])
                L = s.Matrix([ell[0], ell[1], ell[2]-sign*n])
                raw = -s.I*uk.dot(L)*ul
                projected = raw-Q*Q.dot(raw)/Q.dot(Q)
                rate = K.dot(K)+L.dot(L)-Q.dot(Q)
                for j in range(3):
                    packet[j][q] = packet[j].get(q, 0)+n*n*projected[j]/rate
    for j, row in enumerate(packet):
        for k, a in row.items():
            f.zero(s.limit(a, n, s.oo)-V[j].get(k, 0)/4,
                   'full heat-age packet converges to N(A)/4')
    sigma = s.symbols('sigma', positive=True)
    incoming = 2*(n+1)**2+4
    outgoing = 4*(n+1)**2+4
    packet_amplitude = n*n*(s.exp(-incoming*sigma/(n*n))
                         -s.exp(-outgoing*sigma/(n*n)))/(outgoing-incoming)
    f.zero(s.limit(2*(n+1)*packet_amplitude/n, n, s.oo)
           -(s.exp(-2*sigma)-s.exp(-4*sigma)),
           'the complete created curl has a nonzero fast-time coefficient')
    return {'initial_velocity': 'n cos(nz) A; arbitrary fixed amplitude restored by scaling',
            'exact_frequencies': checks, 'initial_low_velocity': '0',
            'actual_fast_curl_peak': 'eta_hat_(2,0,2+2n)/n -> -(a^2/nu)(exp(-2)-exp(-4)) ey at t=1/(nu n^2)',
            'actual_critical_peak': 'liminf mean Phi_deltaB(eta)/n^(3/2) >= [(a^2/nu)(exp(-2)-exp(-4))]^(3/2)',
            'original_energy_mean': '17 nu lambda n^2 after amplitude restoration',
            'full_first_iterate_limit': 'N(A)/(4nu), at t_n=8log(n)/(nu n^2)',
            'scope': 'actual nonlinear remainder and endpoint existence treated separately'}


def complete_comparison():
    A = seed()
    keys = set().union(*(row.keys() for row in A))
    labels = {(*k, sign) for k in keys for sign in (-1, 1)}
    supports = {1: labels}
    for degree in range(2, 7):
        supports[degree] = {tuple(x+y for x, y in zip(a, b))
                            for a in supports[degree-1] for b in labels}
    for degree, modes in supports.items():
        f.need(all(max(map(abs, k)) <= degree for k in modes),
               'all finite comparison modes retain bounded slow labels')
    f.need(all(k[3] != 0 for k in supports[3]), 'the entire cubic comparison has no low carrier')
    f.need((s.Rational(128-6, 128))**2 > s.Rational(7, 8), 'uniform finite high heat gap')
    f.need(s.Rational(6*128+6, 128-6) < 7, 'solenoidal high-high derivatives retain cancellation')
    a, n, tau, E = s.symbols('a n tau E', positive=True)
    C, c = s.Integer(128), s.Rational(7, 8)
    c2 = C*a*a/c
    c3 = 4*C*a*c2
    L = {1: 0, 2: c2, 3: 0}
    H = {1: a*n*E, 2: c2*E, 3: c3*tau*E}
    pairs = [(i, j) for i in range(1, 4) for j in range(1, 4) if i+j >= 4]
    residual = s.expand(8*C*sum(L[i]*L[j]+H[i]*L[j]+n*L[i]*H[j]+H[i]*H[j]
                              for i, j in pairs))
    price = 0
    for term in s.Add.make_args(residual):
        power = term.as_powers_dict()
        pn, pt, pe = [int(power.get(x, 0)) for x in (n, tau, E)]
        coefficient = s.cancel(term/(n**pn*tau**pt*E**pe))
        f.need(pn <= 1 and pt >= 0 and pe >= 0, 'every nonlinear residual keeps a vanishing fast-time price')
        if pe:
            price += coefficient*s.factorial(pt)/(pe*c)**(pt+1)
        else:
            f.need(pn == pt == 0, 'only the constant slow-slow term uses 8log(n)<=n')
            price += coefficient
    S = 40*(a/c+c2/c+c3/c**2)+30*c2
    f.zero(n**-2*(n*n*s.Symbol('X'))**3-n**4*s.Symbol('X')**3,
           'unrestricted nonlinear error is retained in the weighted energy')
    return {'support_counts': {str(k): len(v) for k, v in supports.items()},
            'ordered_residual_pairs': pairs, 'residual_price': str(s.factor(price)),
            'gradient_clock': str(s.factor(S)),
            'envelopes': {'H1': str(H[1]), 'H2': str(H[2]), 'H3': str(H[3]), 'L2': str(c2)},
            'actual_error': 'X=||r||2^2+n^-2||grad r||2^2; Xprime/2 <= a(t)X+Cstar n^4 X^3+res sqrtX',
            'closure': 'M=2exp(S)R; n>=4Cstar exp(S)M^4 gives sqrtX<=M/n through t_n',
            'later_history': 'uniform H1 endpoint cap and L2 convergence supply common local existence and positive-time smooth convergence',
            'scope': 'functional bounds, actual NS continuation, smoothing and delayed interval analytic; no Galerkin closure'}


if __name__ == '__main__':
    print(json.dumps({'target': generated_target(), 'preparation': exact_low_preparation(),
                      'comparison': complete_comparison(),
                      'unforced_original_self_price': 'OPEN; no full-prefix or full-Kref counterexample'},
                     indent=2, sort_keys=True))
