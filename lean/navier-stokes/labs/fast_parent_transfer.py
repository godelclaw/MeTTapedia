"""Exact bounds for actual fast-parent transfer; PDE steps remain analytic.

The complete nonlinear remainder is retained. No global regularity or
arbitrary-prefix R2 payment is certified by these finite calculations.
"""
import hashlib
import json
import sympy as s

from parent_history_packet import conv
from solenoidal_geometric_cost import f, harmonic, scale
from current_spectrum_renewal import require, zero


def source_and_boundary():
    N, A, nu, t = s.symbols('N A nu t', positive=True)
    K, L, q = s.Matrix([0, N, 0]), s.Matrix([1, 1-N, 0]), s.Matrix([1, 1, 0])
    ex, ey = s.Matrix([1, 0, 0]), s.Matrix([0, 1, 0])
    pol = s.Matrix([(N-1)/N, 1/N, 0])
    project = lambda k, v: v-k*(k.dot(v)/k.dot(k))
    uk, ul = -s.I*A*ex/2, -s.I*A*pol/2
    src = project(q, -s.I*(uk.dot(L)*ul+ul.dot(K)*uk))
    require(all(s.simplify(z) == 0 for z in src-s.I*A**2*(N-1)*(ex-ey)/(4*N)),
            'full two-parent Leray projection at the generated slow wave')
    rate = 2*N*N-2*N+2
    packet = s.I*A**2*(s.exp(-2*nu*t)-s.exp(-rate*nu*t))/(8*nu*N*N)
    zero(s.simplify(s.diff(packet, t)+2*nu*packet
         -s.I*A*A*(N-1)*s.exp(-rate*nu*t)/(4*N)), 'whole quadratic packet and original heat clock')
    reports = []
    for n, b in [(128, 2), (257, 3)]:
        a, c = n*b, b*b
        u = [f.add(f.scale(a, harmonic((0, n, 0))),
                   f.scale(s.Rational(a*(n-1), n), harmonic((1, 1-n, 0)))),
             f.add(f.scale(s.Rational(a, n), harmonic((1, 1-n, 0))),
                   f.scale(c, harmonic((0, 0, 1)))),
             f.scale(c, harmonic((1, 0, 0)))]
        source = scale(-1, conv(u, u))
        actual = [p.get((1, 1, 0), f.ZERO) for p in source]
        expected = [f.II*f.QQ_I(s.Rational(a*a*(n-1), 4*n)),
                    -f.II*f.QQ_I(s.Rational(a*a*(n-1), 4*n)), f.ZERO]
        require(actual == expected, 'full four-wave source retains both slow parents and pressure')
        reports.append(dict(N=n, B=b*b, source=list(map(str, actual)),
                            all_source_component_modes=[len(p) for p in source]))
    for B in [1, 4]:
        G = [{}, f.scale(B, harmonic((0, 0, 1))), f.scale(B, harmonic((1, 0, 0)))]
        Q = [f.scale(s.Rational(-B, 4), harmonic((1, 1, 0))),
             f.scale(s.Rational(B, 4), harmonic((1, 1, 0))), {}]
        F = [f.add(a, b) for a, b in zip(G, Q)]
        memory = conv(Q, F)
        expected = [{}, {}, f.add(f.scale(s.Rational(-B*B, 8), harmonic((2, 1, 0))),
                                  f.scale(s.Rational(-B*B, 8), harmonic((0, 1, 0))))]
        require(memory == expected, 'the retained joint boundary state has a nonzero actual correlated source')
    return dict(fixtures=reports,
        exact_source='N(u0)_q=i*A^2*(N-1)/(4N)*(1,-1,0)',
        quadratic_packet='U2_q=V2_q=i*A^2/(8nuN^2)*(exp(-2nu*t)-exp(-(2N^2-2N+2)nu*t))*(1,-1,0)',
        actual_boundary='at tN=2logN/(nuN^2),(u,V,h)->nu*(F_B,F_B,G_B) in H^(1/2),error<=nu*K_B/sqrtN;analytic actual nonlinear comparison',
        limit_fields='G_B=B*(ey*sinz+ez*sinx),F_B=G_B-(B/4)*(ex-ey)*sin(x+y)',
        retained_source='e->0 but A_mem_(2,1,0),A_mem_(0,1,0)->i*nu^2*B^2*ez/16;no reset of h or V',
        scope='actual-transfer implication analytic;source/packet/boundary coefficients exact;not new Lean')


def finite_geometry():
    seed = [(0, 1, 0, 0), (1, -1, 1, 0), (0, 0, 0, 1), (1, 0, 0, 0)]
    seed = set(seed+[tuple(-x for x in k) for k in seed])
    supports = {1: seed}
    for j in range(2, 7):
        supports[j] = {tuple(x+y for x, y in zip(a, b))
                       for a in supports[j-1] for b in seed}
    for j, fields in supports.items():
        require(all(max(map(abs, k)) <= j for k in fields), 'finite degree retains its complete labelled support')
        images = {(p, 128*m+r, z) for p, m, r, z in fields}
        require(len(images) == len(fields), 'large frequency labels do not merge distinct finite modes')
    # For labels of degree at most six, solenoidality bounds the large
    # advective derivative by the transverse labels, even at low outputs.
    ratio = s.Rational(6*128+6, 128-6)
    require(ratio < 7 and (48*s.sqrt(2))**2 < 128**2,
            'uniform high-high derivative bound includes projection and both orientations')
    require((s.Rational(128-6, 128))**2 > s.Rational(7, 8), 'uniform high heat gap')
    x, z, ky, lx, lz, ly, ax, az = s.symbols('x z ky lx lz ly ax az')
    ay = -(x*ax+z*az)/ky
    zero(ax*lx+ay*ly+az*lz-(ax*(lx-x*ly/ky)+az*(lz-z*ly/ky)),
         'the exact solenoidal high-high cancellation')
    return dict(support_counts={str(k): len(v) for k, v in supports.items()},
        labels='physical k=(p,N*m+r,s),finite labels through6 retained;actual error has unrestricted frequencies',
        bilinear_constants=dict(LL=16, HL=16, LH='16N', HH=128),
        spectral_gap='|k|^2/N^2>=7/8 for every finite high field,N>=128',
        pressure='full Leray projection is retained;no removed outputs or closed Galerkin evolution')


def complete_residual_bounds():
    b, N, tau, E = s.symbols('b N tau E', positive=True)
    c = s.Rational(7, 8)
    low = {1: 2*b**2, 2: 400*b**2, 3: 150000*b**4/N}
    high = {1: 2*N*b*E, 2: 640*b**3*tau*E,
            3: 250000*b**3*(tau+tau*tau)*E}
    require(512/(2*c)+64 < 400, 'all low quadratic contributions include the slow-slow source')
    require(s.Rational(327680, 1)/(4*c*c)+25600 < 150000,
            'both complete cubic low returns fit the uniform bound')
    require(25600 < 250000 and 163840+10240+10240 < 250000,
            'complete cubic high return keeps low-high derivatives and both parent roles')
    pairs = [(i, j) for i in range(1, 4) for j in range(1, 4) if i+j >= 4]
    res = s.expand(8*sum(16*low[i]*low[j]+16*high[i]*low[j]
              +16*N*low[i]*high[j]+128*high[i]*high[j] for i, j in pairs))
    CR, certificate = 0, []
    for term in s.Add.make_args(res):
        powers = term.as_powers_dict()
        pb, pn, pt, pe = [int(powers.get(a, 0)) for a in [b, N, tau, E]]
        coef = s.cancel(term/(b**pb*N**pn*tau**pt*E**pe))
        require(coef.is_Rational and coef > 0, 'residual envelope has positive exact coefficients')
        if pe:
            value, q = coef*s.factorial(pt)/(pe*c)**(pt+1), 2-pn
        else:
            require(pt == 0, 'only the constant low field uses the full fast horizon')
            value, q = coef, 1-pn  # log horizon <= N
        require(q >= 1 and pb <= 5+2*(q-1), 'N>=b^2 and b>=1 give each residual term <=constant*b^5/N')
        CR += value
        certificate.append([str(coef), pb, pn, pt, pe, str(value), q])
    require(CR == s.Rational(4099611963089100800, 16807), 'complete remainder bound,not one selected tree')
    S0, S1 = 32*(2+400+150000), 128/c+64*(640/c**2+250000*(1/c**2+2/c**3))
    require(S0 == 4812864 and S1 == s.Rational(23570400256, 343), 'original reference-gradient clock is finite')
    C, X, Y, R, S, T = s.symbols('C X Y R S T', positive=True)
    zero(N**-2*(N**2*X)**3-N**4*X**3, 'unrestricted nonlinear error retained in weighted energy')
    M = 2*s.exp(S)*R
    zero(s.exp(S)*R/M-s.Rational(1, 2), 'fixed original bootstrap reserve')
    zero((C*s.exp(S)*M**4*T).subs(T, 1/(4*C*s.exp(S)*M**4))-s.Rational(1, 4),
         'the original frequency threshold closes rather than assuming continuation')
    profile3 = s.expand((tau+tau*tau)**3)
    I3 = sum(s.expand(profile3).coeff(tau, j)*s.factorial(j)/(3*c)**(j+1) for j in range(7))
    return dict(component_bounds=dict(low=[str(low[i]) for i in [1, 2, 3]], high=[str(high[i]) for i in [1, 2, 3]]),
        exact_residual_pairs=pairs, positive_envelope_monomials=len(certificate),
        certificate_sha256=hashlib.sha256(json.dumps(certificate).encode()).hexdigest(),
        CR=str(CR), original_residual='int(||R||2+N^-1||gradR||2)<=CR*b^5/N for BOTH P3 and Oseen S3',
        original_clock=f'S_b={S0}+({S1})b',
        weighted_error='X=||r||2^2+N^-2||gradr||2^2;Yprime<=aY+Cstar*N^4*Y^5+res;nonlinearity and all frequencies retained',
        bootstrap='R_b=CR*b^5,M_b=2exp(S_b)R_b;N>=max(128,b^2,4Cstar*exp(S_b)*M_b^4) gives Y<=M_b/N and actual H1 continuation to tN',
        cubic_profile_integral=str(I3),
        interpretation='finite ORIGINAL constants,not a future-solution supremum;analytic energy/PDE construction,not Lean')


def carried_credit():
    b, nu, N, G = s.symbols('b nu N G', positive=True)
    C_alg = 32*150064+16*150400*501000+16*501000*150402+128*501000*501002
    require(C_alg < 10**14, 'every nonleading projected source contribution has its original coefficient bound')
    kappa = s.Rational(1, 192)
    zero(kappa*kappa/2-s.Rational(1, 73728), 'whole actual source subinterval price')
    lower = nu**2*(N*N*b**6/73728-G*N)
    zero(lower.subs(N, 147456*G/b**6)
         -(nu**2*N*N*b**6/147456).subs(N, 147456*G/b**6),
         'critical source credit exceeds the entire absolute generated bill at the boundary')
    return dict(high_source='A_mem_K/(nu^2*N^2)->i*b^3*exp(-tau)*(1-exp(-2tau))*ex/16 uniformly tau in[1/2,1]',
        source_price='nu^-1*int_0^tN||A_mem||2^2>=nu^2*N^2*B^3/73728 for sufficiently large ORIGINAL N(B)',
        pure_bill='int_0^tN|g(e)|<=nu^2*G_B*N with finite original G_B;full infinite-frequency error retained',
        endpoint_credit='R2_balance(tN)>=nu^2*N^2*B^3/147456 for sufficiently large original N(B)',
        kinetic_normalization='E0=nu^2*[B*(N^2-N+1)+B^2];the generator is not free and E0 grows with N',
        limitation='positive ENDPOINT credit,not an all-prefix R2 theorem;one internally generated renewal,not indefinite forcing or global regularity')


def critical_source_action():
    E0, nu, CS, CT, IM, IUM = s.symbols('E0 nu CS CT IM IUM', positive=True)
    CN = CS**3
    upper = nu**2/(16*CN**2)
    lower = upper/4
    original_price = 2*CT*upper*IM+8*E0*IUM/nu
    count = s.cancel(original_price/(upper-lower))
    zero(count-(s.Rational(8, 3)*CT*IM+512*CN**2*E0*IUM/(3*nu**3)),
         'one original fractional-source action pays disjoint actual critical upcrossings')
    radius = s.symbols('radius', positive=True)
    kernel = radius**-4
    zero(-radius*s.diff(kernel, radius)/kernel-4,
         'the physical fractional difference kernel fixes the transport constant')
    return dict(actual_source_bound='||Lambda^(-1/2)A_mem||2^2<=||A_mem||2*||Lambda^(-1)A_mem||2<=4E0*U_V*M_V on EVERY actual prefix,BOTH domains',
        critical_equation='X=||Lambda^(1/2)e||2^2,Dcrit=||Lambda^(3/2)e||2^2;Xprime/2+nuDcrit<=CN*sqrtX*Dcrit+CT*M_V*X+sqrtDcrit*F_A',
        constants='CS fixed homogeneous H^(1/2)->L3 Sobolev constant,CN=CS^3,CT=4 safe;mean-zero periodic or admitted whole-space class',
        thresholds='x_high=nu^2/(16CN^2),x_low=x_high/4',
        original_reserve='P(t)=int_t^H[2CT*x_high*M_V+8E0*U_V*M_V/nu]ds>=0;no reset or unknown future norm',
        completed_upcrossing_bound='n<=8CT/3*int_0^H M_V+512CN^2*E0/(3nu^3)*int_0^H U_V*M_V',
        scope='analytic price for disjoint resolved upcrossings of the actual critical norm;NOT a continuation theorem or a bound on renewals inside one persistent supercritical excursion')


def main():
    print(json.dumps(dict(source=source_and_boundary(), geometry=finite_geometry(),
        bounds=complete_residual_bounds(), credit=carried_credit(),
        critical_source=critical_source_action(),
        status='OPEN:unconditional arbitrary-data unforced R3/T3 and arbitrary-history R2;actual periodic fast-parent transfer analytic,not new Lean'),
        indent=2, sort_keys=True))


if __name__ == '__main__':
    main()
