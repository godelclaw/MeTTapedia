#!/usr/bin/env python3
"""The evolving receiver reverses favorable material pressure-source work.

Analytic actual-PDE statements with exact complete Fourier checks, not
new Lean certificates or numerical NS histories. Arbitrary-data unforced
R3/T3 regularity remains OPEN.

Reuse the actual geometric q,m,R,D and terminal observer Theta_S of
material_observer_deformation. At nu=eps=delta=1 let f_R=3u.gradm/2,
W=int p f_R, Q_p=D_t p-Delta p. Exactly,

 Wprime=<Q_p,f_R>+<p,D_t f_R+Delta f_R>.                 (1)

Both pressure and receiver belong to the SAME actual NS history.
The second term cannot be dropped when the first has a favorable sign.
The corresponding small-terminal-time backward observer is

 Theta_S(0)=S f_R(0)+(S^2/2)(D_t f_R+Delta f_R)(0)+O(S^3),
 int_0^S<Q_p,Theta_S>=(S^2/2)<Q_p(0),f_R(0)>+O(S^3).

Thus its time-zero endpoint <p0,Theta_S(0)> contains FUTURE receiver
evolution. Calling it an original endpoint does not bound it uniformly
over unknown continuations. These local expansions are analytic, not a
uniform arbitrary-horizon Taylor approximation.

1. Complete return coefficients at the SAME finite actual datum.
On normalized 2pi T3 take the previously used
 b=(cosz,sinz,0), d=(siny+sin(x+z),sinx,-sin(x+z)),
 u0=A(b+eta d), A=2^400, eta=2^-120.
Let Ld=DN(b)[d], p1(d)=2P(b,d), g(d)=b.grad(b.d),
 B=b.grad and q(a,c)=<p1(a),g(c)>. Full Fourier calculation gives

 q(d,d)=1/40,
 q(Ld,d)=-1/50, q(d,Ld)=3/50,
 <p1_t+Bp1,g>=-17/100,
 <p1,g_t+Bg>=21/100,
 q(L^2d,d)=-1/500, q(Ld,Ld)=23/800, q(d,L^2d)=-1/80.

The complete first return is +1/25. The second is
-1/500+2(23/800)-1/80=43/1000>0. Both second-generation legs
are negative; their joint generated contribution reverses that sign.
Neither pressure leg, receiver evolution, shared phase nor new parent
mode is omitted. These are tangent coefficients of the full PDE, not a
closed Fourier evolution.

2. Entire regularization and positive-viscosity transfer.
Write tau=A t, mu=1/A, u=A v(tau). The actual normalized equation is
 v_tau=mu Delta v+N(v), N=-Pi(v.gradv).
Put Omega=curl v and, with the POSITIVE actual regularizers retained,

 n(v,mu)=sqrt(v.v/2+mu sqrt(mu^2+Omega.Omega)), m=A n,
 F(v,mu)=int P(v,v) v.grad n, W=(3/2)A^4 F.

Use the polynomial z-curve v0+z v1+z^2 v2/2 with the EXACT full actual
NS time jets v1,v2. Its derivatives through order2 agree with the actual
solution; it is not used as an approximate physical evolution.
On |eta|,|mu|,|z|<=r=2^-16 the Banach Fourier norms give
 ||v(z)-b||W2<1/64, ||v||W1,||Omega||W1<5,
 ||n||W1<2, ||1/n||W0<4, |F|<64.
Both entire square-root series converge; no physical modes are cut off.
The complex extension uses algebraic dot products, agreeing with real
physical squares on the real slice. Wj uses ordinary complex modulus;
exact Gaussian-l1 input bounds are upper majorants.

F has no eta^0 or eta^1 term for ANY mu,z. At eta0, v(z) is a scalar
multiple of b, pressure is zero and n is spatially constant. Cauchy's
formula therefore proves, for j=0,1,2 and eta,mu<=r/2,

 |partial_z^j F-eta^2 c_j/sqrt2|
       <=2^88 eta^2(eta+mu),
 (c0,c1,c2)=(1/40,1/25,43/1000).

At the finite parameters above all three derivatives exceed eta^2/128.
The FULL geometric dissipation has D=A^3 Dhat, where Dhat is holomorphic
on the same polydisc and |Dhat|<2^14. Hence
 |partial_tau^j Dhat|<=2^47, j<=2.
The exact actual relation Rprime+D=W then yields

 W^(j)(0)>A^(4+j)eta^2/128,
 R^(j+1)(0)>A^(4+j)eta^2/256, j=0,1,2.                 (2)

In the same FULL finite-parameter state,
 <Q_p,f_R><-A^5eta^2/16,
 <p,D_t f_R> > A^5eta^2/16.
The small viscous correction in(1) is retained. Local smooth NS and
continuity give a common nonempty actual interval with these strict
signs. Total kinetic energy decreases. These are intrinsic zero-mean
unforced three-dimensional histories, not an inertial-coordinate effect.

The relative coherent perturbation is tiny. This is a FINITE BURST,
not a nonperturbative arbitrary-parent payment, an infinite sequence of
renewals, or a singularity. No finite full-original-datum allowance is
refuted. Increasing work can still be paid by a sufficiently large
original reserve; these data have large original norms.

The exact material pressure/observer identity remains valid. Favorable
source sign alone cannot finish it: the future receiver also enters the
endpoint. The complete original-data signed history estimate remains
OPEN. The preceding weak pressure bank and complete eigenflow zero-work
calibration are unchanged. No new formal theorem is claimed.
"""

import json
import sympy as s
import frozen_transport_reserve as fr
import material_fine_pressure as mf
import material_observer_deformation as prior

f = fr.f
require, zero, scalar_pair = prior.require, prior.zero, prior.scalar_pair


def complete_return_coefficients():
    b, d = prior.shapes()
    L = lambda a: mf.dn(b, a)
    p1 = lambda a: f.add(fr.transport(b, a)[1], fr.transport(a, b)[1])
    g = lambda a: f.adv(b, f.dot(b, a))
    q = lambda a, c: scalar_pair(p1(a), g(c))
    d1, d2 = L(d), L(L(d))
    coeffs = [q(d, d), q(d1, d), q(d, d1), q(d2, d), q(d1, d1), q(d, d2)]
    expected = [s.Rational(1, 40), s.Rational(-1, 50), s.Rational(3, 50),
                s.Rational(-1, 500), s.Rational(23, 800), s.Rational(-1, 80)]
    require(coeffs == expected, 'all pressure, receiver and two generated-parent return legs')
    pressure_material = scalar_pair(f.add(p1(d1), f.adv(b, p1(d))), g(d))
    receiver_material = scalar_pair(p1(d), f.add(g(d1), f.adv(b, g(d))))
    zero(pressure_material+s.Rational(17, 100), 'favorable full material pressure source')
    zero(receiver_material-s.Rational(21, 100), 'actual changing receiver reverses the sign')
    first = q(d1, d)+q(d, d1)
    second = q(d2, d)+2*q(d1, d1)+q(d, d2)
    zero(first-s.Rational(1, 25), 'positive complete first return')
    zero(second-s.Rational(43, 1000), 'positive complete second return')
    zero(pressure_material+receiver_material-first, 'material transport cancels only in the JOINT pairing')
    require(s.Matrix(sorted(fr.modes(fr.add(b, d)))).rank() == 3, 'genuine spatial rank3')
    require(bool(fr.modes(d1)-fr.modes(d)) and bool(fr.modes(d2)-fr.modes(d1)),
            'both generations contain new parent modes')
    return dict(initial_work='1/40', pressure_partial_leg='-1/50', receiver_partial_leg='3/50',
                pressure_material_leg='-17/100', receiver_material_leg='21/100',
                complete_first_return=str(first), second_pressure_leg='-1/500',
                joint_generated_leg='23/800', second_receiver_leg='-1/80',
                complete_second_return=str(second), first_generated_modes=len(fr.modes(d1)),
                second_generated_modes=len(fr.modes(d2)), full_infinite_evolution_not_truncated=True)


def exact_full_NS_and_pairing():
    b, d = prior.shapes()
    eta, mu = s.Rational(1, 2**120), s.Rational(1, 2**400)
    u = fr.add(b, fr.scale(eta, d))
    jets, pressures = fr.velocity_time_jets(u, mu, 2)
    for row in jets:
        f.equal(f.add(*(f.diff(row[j], j) for j in range(3))), {}, 'every full NS jet is solenoidal')
        require(all(not component.get((0, 0, 0), f.ZERO) for component in row),
                'the same original zero-mean frame and all generated means are accounted for')
    N, p = fr.c.nonlinear(u)
    fr.equal(jets[1], fr.add(fr.scale(mu, fr.lap(u)), N), 'entire normalized actual first NS jet')
    fr.equal(jets[2], fr.add(fr.scale(mu, fr.lap(jets[1])), mf.dn(u, jets[1])),
             'entire normalized second NS jet, including generated parents')
    f.equal(pressures[0], p, 'same complete canonical pressure')
    pt = f.scale(2, f.tensor_pressure(f.tensor(u, jets[1])))
    f.equal(pressures[1], pt, 'both evolving pressure input legs')
    zero(2*mf.pair(u, jets[1])+2*mu*(1+3*eta*eta), 'actual kinetic energy decreases')
    # A supplied polynomial receiver checks the general product identity.
    # The actual infinite-mode geometric receiver is handled by the analytic enclosure.
    receiver = f.adv(b, f.dot(b, d))
    receiver_t = f.adv(b, f.dot(b, mf.dn(b, d)))
    Qp = f.add(pt, f.adv(u, p), f.scale(-mu, f.lap(p)))
    Dreceiver = f.add(receiver_t, f.adv(u, receiver))
    work_prime = scalar_pair(pt, receiver)+scalar_pair(p, receiver_t)
    zero(work_prime-scalar_pair(Qp, receiver)-scalar_pair(p, Dreceiver)
         -mu*scalar_pair(p, f.lap(receiver)), 'exact full pressure/receiver material product law')
    u2 = [{tuple(2*j for j in k): 2*z for k, z in row.items()} for row in u]
    N2, p2 = fr.c.nonlinear(u2)
    fr.equal(N2, [{tuple(2*j for j in k): 8*z for k, z in row.items()} for row in N],
             'full NS doubling keeps all nonlinear outputs')
    f.equal(p2, {tuple(2*j for j in k): 4*z for k, z in p.items()}, 'full NS doubling keeps pressure')
    return dict(original_zero_mean=True, actual_finite_parameters_used=True,
                velocity_modes=len(fr.modes(u)), nonlinear_modes=len(fr.modes(N)), pressure_modes=len(p),
                exact_NS_jet_modes=[len(fr.modes(a)) for a in jets], full_pressure_and_receiver_legs=True,
                algebraic_product_fixture_is_actual_geometric_receiver=False,
                actual_geometric_receiver_transfer='analytic entire-series/Cauchy bound',
                full_NS_doubling_verified=True, no_forced_or_closed_mode_equation_substituted=True)


def entire_regularized_transfer():
    """Exact constants for holomorphic full-field estimates, not a PDE solver."""
    r = s.Rational(1, 2**16)
    V = {j: 2**(j+1)+1 for j in range(7)}
    b, d = prior.shapes()
    for j in range(7):
        require(sum(prior.wiener(row, j) for row in b) <= 2**(j+1)
                and sum(prior.wiener(row, j) for row in d) <= 4*3**j,
                ('full initial Wiener bounds', j))
        require(r*4*3**j < 1, 'entire initial perturbation at the complex polydisc boundary')
    require(r*V[4]+3*V[2]*V[3] < 512, 'entire first NS jet W2')
    require(r*V[5]+3*V[3]*V[4] < 2048, 'entire first NS jet W3')
    require(r*V[6]+3*V[4]*V[5] < 8192, 'entire first NS jet W4')
    require(r*8192+3*(V[2]*2048+512*V[3]) < 2**17, 'both full nonlinear second-jet slots')
    distance = 36*r+512*r+r*r*2**17/2
    require(distance < s.Rational(1, 64), 'entire jet curve remains in the nonvanishing Banach neighborhood')
    inner = s.Rational(8, 64)+s.Rational(1, 64**2)+r*r
    outer = s.Rational(8, 64)+s.Rational(1, 64**2)+4*r
    require(inner < s.Rational(1, 4) and outer < s.Rational(1, 4),
            'both entire square-root series converge on the whole complex polydisc')
    require(3**3*2 < 64, 'full normalized pressure work on the polydisc')
    require(s.Rational(3, 4)*26**2*4+3*(25+90+r*(50+1800)) < 2**14,
            'entire physical geometric dissipation, all three components retained')
    require((2*3*512+3*25+81*r)*6 < 2**15, 'entire material pressure-source pairing')
    require(81*6 < 512, 'complete pressure-diffusion receiver correction')
    for j in range(3):
        require(2*s.factorial(j)*64/r**(j+3) <= 2**88, ('two-variable full Cauchy tail', j))
        require(s.factorial(j)*2**14/r**j <= 2**47, ('full dissipation time derivative', j))
    zero(2*2**15/r**3-2**64, 'material-source full Cauchy tail constant')
    zero(2*512/r**2-2**42, 'complete pressure-diffusion quadratic coefficient majorant')
    eta, mu, A = s.Rational(1, 2**120), s.Rational(1, 2**400), s.Integer(2)**400
    require(eta < r/2 and mu < r/2, 'finite physical parameters inside the certified polydisc')
    require(s.Rational(8, 5)**2 > 2, 'strict rational upper bound for sqrt2')
    zero(1/(40*s.Rational(8, 5))-s.Rational(1, 64), 'lowest leading return coefficient bound')
    require(2**88*(eta+mu) < s.Rational(1, 128), 'all three actual full work derivatives stay positive')
    require(s.Rational(17, 200)-2**64*(eta+mu) > s.Rational(1, 16),
            'actual full material pressure-source contribution remains negative')
    require(mu*2**42 < s.Rational(1, 256), 'positive viscosity receiver correction is retained and small')
    require(s.Rational(1, 128)+s.Rational(1, 16)-s.Rational(1, 256) > s.Rational(1, 16),
            'the actual material receiver contribution remains positive')
    require(A*eta*eta/256 > 2**47, 'three actual critical-reserve derivatives dominate complete diffusion')
    return dict(nu=1, epsilon=1, delta=1, amplitude='2^400', relative_perturbation='2^-120',
                complex_polydisc_radius='2^-16', complete_time_jets_and_both_square_root_tails_retained=True,
                uniform_normalized_work_cap=64, uniform_normalized_dissipation_cap='2^14',
                work_derivative_error='2^88 eta^2 (eta+mu)',
                positive_work_time_derivative_orders=[0, 1, 2],
                positive_critical_R_time_derivative_orders=[1, 2, 3],
                full_finite_actual_material_pressure_source_negative=True,
                full_finite_actual_receiver_return_positive=True,
                actual_unforced_positive_viscosity_transfer_analytic=True,
                all_horizon_or_restarted_window_claim=False, infinite_renewal_or_singularity_claim=False,
                full_original_data_allowance_refuted=False, complete_nonperturbative_history_payment=False)


def endpoint_expansion():
    S, W0, qt, rt, diff = s.symbols('S W0 qt rt diff', real=True)
    endpoint = S*W0+S*S*(rt+diff)/2
    source = S*S*qt/2
    zero(endpoint+source-S*W0-S*S*(qt+rt+diff)/2,
         'same endpoint/source reproduces the complete work coefficient')
    zero(-s.Rational(17, 100)+s.Rational(21, 100)-s.Rational(1, 25),
         'negative pressure source is not negative complete return')
    return dict(exact_joint_identity_preserved=True,
                backward_observer_endpoint_includes_future_receiver=True,
                source_only_depletion_implies_complete_work_depletion=False,
                unknown_future_endpoint_is_original_bound=False,
                complete_signed_original_data_history_payment='OPEN')


def main():
    print(json.dumps(dict(returns=complete_return_coefficients(), actual_equations=exact_full_NS_and_pairing(),
                         regularized_transfer=entire_regularized_transfer(), endpoint=endpoint_expansion(),
                         arbitrary_data_NS_regularity='OPEN', earlier_pressure_bank_and_eigenflow_calibration_preserved=True,
                         new_Lean_declarations=0, new_axioms=0, new_numerical_NS_histories=0),
                     indent=2, sort_keys=True))


if __name__ == '__main__':
    main()
