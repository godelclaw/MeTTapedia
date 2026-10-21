"""Thermal pressure-stock counterexample and a relative renewal identity.

The finite Fourier coefficients, differentials and scalar completions are
exact. Actual NS intervals, the relative field identity and continuation
are analytic in README.md, not new Lean-certified results.
"""
import json
import sympy as sp

from current_spectrum_renewal import lap, nonlinear, require, zero
from cyclic_pressure_history import velocity_time_jets
from directional_pressure_clock import l1
from solenoidal_geometric_cost import add, eqv, f, harmonic, planar_velocity, pm, scale


def mean(p):
    return sp.Rational(pm.mean(p))


def trace_pair(A, B):
    return f.add(*(f.mul(A[i][j], B[j][i]) for i in range(3) for j in range(3)))


def thermal_counterexample():
    eps = sp.Rational(1, 256)
    g = f.add(harmonic((0, 1, 0)),
              f.scale(-sp.Rational(1, 2), harmonic((0, 3, 0))),
              f.scale(sp.Rational(1, 6), harmonic((0, 5, 0))))
    perturbation = planar_velocity(f.scale(eps, f.mul(harmonic((1, 0, 0), 'cos'), g)), {})
    u = add(planar_velocity(harmonic((0, 1, 0), 'cos'), {}), perturbation)
    B, omega = f.jac(u), f.curl(u)
    f.equal(pm.divergence(u), {}, 'the initial datum is incompressible')
    require(not u[2] and not omega[0] and not omega[1], 'literal planar class')
    eqv(f.matvec(B, omega), [{}, {}, {}], 'no vorticity stretching')
    q = trace_pair(B, B)
    viscous = f.scale(-2, f.add(*(trace_pair(
        [[f.diff(B[i][j], k) for j in range(3)] for i in range(3)],
        [[f.diff(B[i][j], k) for j in range(3)] for i in range(3)]) for k in range(3))))
    heat_rate = f.scale(2, trace_pair(B, f.jac(lap(u))))
    f.equal(f.add(heat_rate, f.scale(-1, f.lap(q))), viscous,
            'the whole signed viscosity source, not a square norm')
    N = nonlinear(u)
    jets, pressures = velocity_time_jets(u, 1, 1)
    eqv(jets[1], add(lap(u), N), 'full NS tangent, with all pressure outputs')
    H = f.hess(pressures[0])
    f.equal(f.add(f.lap(pressures[0]), q), {}, 'actual pressure Poisson equation')
    cubic = f.add(*(f.mul(f.mul(B[i][j], B[j][k]), B[k][i])
                    for i in range(3) for j in range(3) for k in range(3)))
    pressure_source = f.add(*(f.mul(B[i][j], H[i][j])
                              for i in range(3) for j in range(3)))
    full_rate = f.scale(2, trace_pair(B, f.jac(jets[1])))
    eulerian_source = f.add(f.scale(-2, cubic), f.scale(-2, pressure_source))
    f.equal(f.add(full_rate, f.adv(u, q), f.scale(-1, f.lap(q))),
            f.add(eulerian_source, viscous), 'full actual pressure-source identity')
    relative_rate = f.add(full_rate, f.scale(-1, heat_rate))
    f.equal(relative_rate, f.scale(2, trace_pair(B, f.jac(N))),
            'actual minus original heat removes the same viscosity, not the nonlinearity')
    Q0, Z0, E0 = mean(f.mul(q, q)), mean(pm.pair(B, B)), mean(f.dot(u, u))
    v, G = mean(f.mul(q, viscous)), mean(f.dot(f.grad(q), f.grad(q)))
    zero(mean(f.dot(u, jets[1]))+Z0, 'actual kinetic energy decreases')
    curl_gradient = sum(mean(f.dot(f.grad(p), f.grad(p))) for p in omega)
    zero(mean(f.dot(omega, f.curl(jets[1])))+curl_gradient,
         'actual enstrophy also decreases while the pressure stock grows')
    zero(mean(f.mul(q, eulerian_source)), 'the retained Euler pressure pairing vanishes by parity')
    zero(mean(f.mul(q, f.adv(u, q))), 'actual transport has zero integrated work')
    zero(v - G - sp.Rational(240337, 695784701952), 'strict thermal increase of the old stock')
    margin = v - sp.Rational(3, 8)*G
    zero(margin - sp.Rational(19397707, 1855425871872), 'fixed-price failure coefficient')
    require(margin > 0 and v > G and 0 < E0 < 1 and 0 < Z0 < 1 and 0 < Q0 < 1,
            'the sign and original norm bounds are strict rational facts')
    A = f.jac(perturbation)
    m_perturb = sum(l1(p) for row in A for p in row)
    l_perturb = sum(l1(f.diff(p, k)) for row in A for p in row for k in range(3))
    require(1 + m_perturb <= sp.Rational(5, 4)
            and 1 + l_perturb <= 2, 'original M,L bounds include the whole datum')
    at_origin = [[sum(c for c in p.values()) for p in row] for row in B]
    zero(f.QQ_I.to_sympy(at_origin[0][1])+1, 'M >= 1 at the fixed observation point')
    # ell <= 1, c_delta < 4, L/M <= 2: log_+(ell*c_delta*L/M) < log 8 < 3.
    require(sp.E > 2 and sp.E**3 > 8, 'logarithmic clock uses exp(3)>8')
    gamma_upper, lambda_upper, nu = 80, 83, 2**27
    price_upper = sp.Rational(lambda_upper)*(sp.Rational(1, 2) + sp.Rational(9, 4)**2)
    require(nu*margin > price_upper, 'one explicit positive viscosity refutes the registered price')
    relative_norm = mean(f.mul(relative_rate, relative_rate))
    require(relative_norm > 0 and mean(f.dot(N, N)) > 0,
            'the actual solution has genuine nonlinear generation')
    return dict(
        domain='normalized 2pi-periodic T3; actual planar NS subclass',
        streamfunction='psi=cos y+(1/256)cos x[sin y-(1/2)sin(3y)+(1/6)sin(5y)]',
        velocity='u0=(partial_y psi,-partial_x psi,0)',
        full_counts=dict(velocity=[len(p) for p in u], nonlinear=[len(p) for p in N],
                         pressure=len(pressures[0]), q=len(q)),
        original_norms=dict(E0=str(E0), Z0=str(Z0), q_squared=str(Q0),
                            M_bounds=['1', '5/4'], L_upper='2'),
        signed_thermal_pairing=str(v), q_gradient_squared=str(G),
        old_stock_rate_over_T0_squared_nu=str(v-G),
        exact_fixed_price_margin_over_T0_squared_nu=str(margin),
        full_Euler_source_pairing='0',
        kinetic_rate_over_nu=str(-2*Z0), enstrophy_rate_over_nu=str(-2*curl_gradient),
        counter_price='R_actual<=Diss/2+Lambda0(F+Z)',
        fixed_parameters=dict(H=1, nu=nu, T0='1/(M+1)', delta='(M+1)^2',
                              Gamma0_upper=gamma_upper, Lambda0_upper=lambda_upper),
        strict_price_gap_after_dividing_T0_squared=str(nu*margin-price_upper),
        relative_second_derivative_over_T0_squared=str(relative_norm),
        physical_scope='planar preservation and local existence give actual positive NS intervals; the full q source is retained; b=C=D=0 for every delta in this class',
        refuted='only the precisely fixed pointwise price; the old stock also need not decrease under pure diffusion',
        limitation='not a counterexample to an original-data integrated debit, stochastic-geometric mechanism or regularity; no infinite renewal and no finite-mode closure')


def relative_differentials():
    t = sp.symbols('t', real=True)
    delta = sp.symbols('delta', positive=True)
    B, A, H = [sp.Matrix(3, 3, sp.symbols(prefix+'0:9', real=True))
               for prefix in ('B', 'A', 'H')]
    w, v = [sp.Matrix(sp.symbols(prefix+'0:3', real=True)) for prefix in ('w', 'v')]
    d, z, bw = w.dot(w)+delta, w.dot(v), B*w
    psi = lambda M, a: M*a/sp.sqrt(a.dot(a)+delta)
    first = (A*w+B*v)/sp.sqrt(d)-z*bw/d**sp.Rational(3, 2)
    second = (2*A*v/sp.sqrt(d)-2*z*(A*w+B*v)/d**sp.Rational(3, 2)
              -v.dot(v)*bw/d**sp.Rational(3, 2)+3*z*z*bw/d**sp.Rational(5, 2))
    shifted = psi(B+t*A, w+t*v)
    for e in shifted.diff(t).subs(t, 0)-first:
        zero(e, 'complete first directional-strain differential')
    for e in shifted.diff(t, 2).subs(t, 0)-second:
        zero(e, 'all mixed covariance terms in the strain normalization')
    material = first.subs(dict(zip(list(A)+list(v), list(-B*B-H)+list(B*w))), simultaneous=True)
    for e in material+H*w/sp.sqrt(d)+w.dot(B*w)*bw/d**sp.Rational(3, 2):
        zero(e, 'full nonlinear matrix-square cancellation retains pressure')
    return dict(
        definitions='Psi(B,omega)=Bomega/sqrt(|omega|^2+delta),Phi(B,omega)=Psi tensor n; h=H_(nu t)u0 uses the original datum and clock',
        relative_state='s=b-b_h,r=q-q_h,D=T(C_u)-T(C_h),W=D-T0 r,F_rel=(||s||2^2+||W||2^2)/2>=0,F_rel(0)=0',
        covariance='DeltaPsi=sum_j[D2Psi_u[(partial_jB,partial_jomega)]^2-D2Psi_h[(partial_jBh,partial_jomegah)]^2]; analogous DeltaPhi and DeltaQ=sum_j[tr((partial_jB)^2)-tr((partial_jBh)^2)]',
        exact_s='(Dt-nuDelta)s=-(Hessp)n-a b-nu DeltaPsi-u.grad b_h',
        exact_r='(Dt-nuDelta)r=-2tr(B^3)-2S:Hessp-2nu DeltaQ-u.grad q_h',
        exact_D='(Dt-nuDelta)D=A_n q+[u.grad,T]C_u+T[b tensor b-2aC_u-nu DeltaPhi]-u.grad T(C_h)',
        exact_W='(Dt-nuDelta)W=A_n q+R_W-u.grad(T(C_h)-T0q_h)',
        R_W='[u.grad,T]C_u+T[b tensor b-2aC_u-nu DeltaPhi]+2T0tr(B^3)+2T0S:Hessp+2nuT0 DeltaQ',
        important_source='the actual source-pressure term 2T0S:Hessp remains in R_W; the square from A_n does not pay it automatically',
        trust='Psi differentials exact; Phi differentials reused from directional_pressure_clock; general function-space equations analytic, not Lean-certified')


def relative_energy():
    T0, nu, E0 = sp.symbols('T0 nu E0', positive=True)
    x, y = sp.symbols('x y', real=True)
    zero(T0*y*y/4+x*x/T0-x*y-(x/sp.sqrt(T0)-sp.sqrt(T0)*y/2)**2,
         'each of the three correlated pressure payments retains its quarter')
    zero(-T0+3*T0/4+T0/4, 'one positive pressure quarter survives')
    zero(2*E0/(nu*T0)+2*E0/(nu*T0)+E0/(2*nu*T0)-9*E0/(2*nu*T0),
         'the complete lower-order price uses one original energy datum')
    return dict(
        remaining='R_rel=<s,-a b-nu DeltaPsi>+<W,R_W>',
        pressure_square='(T0/4)||Hessp n||2^2 remains after treating -<s,Hessp n>,<D,A_nq>,T0<q_h,A_nq> jointly',
        dissipation='D_rel=(3nu/4)(||grad s||2^2+||grad W||2^2)+(T0/4)||Hessp n||2^2',
        exact_unpaid_target='int_0^S R_rel<=theta int_0^S D_rel+B_rel(u0,nu,H),0<=theta<1,for EVERY actual same-datum prefix on BOTH domains; OPEN',
        original_known_price='B_known=9E0/(2nuT0)+E0H/nu*[M^2+(Gamma0+T0M^2)^2]',
        reference_fields='int||s||2^2<=2E0/nu,int||D||2^2<=2E0/nu,int||q_h||2^2<=M^2E0/(2nu); all original-reference advection retains its integration-by-parts price',
        heat_consumer_cost='int||b_h||6^2<=C_D Z0/(2nu); apply Sobolev to the mean-zero heat gradient on T3, not to the generally nonzero-mean b_h',
        continuation='a finite original B_rel bounds int||grad s||2^2 and then int||b||6^2; the previously derived directional-strain criterion feeds existing R3/T3 continuation consumers',
        compatibility='retain the same h(t),q_h(t),shared fields and signed covariance differences through composition; no restarting reference time or resource account',
        limitation='zero initial relative stock does not pay its nonlinear generation; the counterexample removes a false price, not the arbitrary-history obstruction')


def main():
    print(json.dumps(dict(thermal_counterexample=thermal_counterexample(),
                         relative_differentials=relative_differentials(),
                         relative_energy=relative_energy(),
                         status='OPEN:unconditional arbitrary-data unforced R3/T3 regularity; fixed old pointwise price REFUTED; relative-covariance payment UNPROVED; no new Lean declarations'),
                     indent=2, sort_keys=True))


if __name__ == '__main__':
    main()
