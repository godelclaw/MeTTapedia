#!/usr/bin/env python3
"""An original-energy bank pays normalized actual tangent renewal.

Analytic all-prefix estimates with exact algebra and complete NS fixtures,
not new Lean proofs. Arbitrary-data unforced R3/T3 regularity remains OPEN.

Reuse the ACTUAL Eulerian tangent a=u_t=nu Delta u+N(u), N=-Pi(u.grad u),
and the existing current_spectrum_renewal/tangent_payment_audit identities:
 E=||u||2^2, M=||Lambda^(1/2)u||2^2, Z=||grad u||2^2,
 L=||Lambda^(3/2)u||2^2, zeta=||Lambda^(-1/2)a||2^2,
 D_a=||Lambda^(1/2)a||2^2, Y=||Lambda^(-1/2)N(u)||2^2,
 T_a=2<Lambda^(-1)a,DN(u)[a]>.
Then Eprime=-2nu Z, zeta_prime+2nuD_a=T_a,
 Mprime+nuL=(Y-zeta)/nu. The SAME unforced history gives
 M^2<=E0 Z, zeta M>=nu^2Z^2.

The existing full transport/deformation estimate, with a fixed qualifying
domain Sobolev constant S>=1, is
 T_a<=nu D_a+27S^6 Z^2 zeta/nu^3.
It follows from T_a=4int u^T symgrad(Lambda^-1 a)a and ordinary Sobolev,
interpolation and Young. Pressure cancels only from that solenoidal
pairing, not from the physical fluid or a_t. Both domains retain the
stated smooth-prefix Sobolev hypotheses; remove the original conserved
periodic mean ONCE in its fixed Galilean frame.

1. Use the already defined saturated stock with ORIGINAL alpha>0:
 Q=M+8M zeta/(zeta+alpha M),
 qM=1+8zeta^2/(zeta+alpha M)^2,
 qa=8alpha M^2/(zeta+alpha M)^2.
The two actual Gram constraints and saturation imply the NEW bound

 qa(T_a-nuD_a)<=kappa_tan Z M<=kappa_tan Z Q,
 kappa_tan=216S^6 alpha E0/nu^5.                       (T)

This holds at EVERY amplitude on EVERY available actual prefix. No
future velocity, enstrophy cap, preserved geometry or smallness is used.
For den=zeta+alpha M and C=27S^6/nu^3, the exact nonnegative certificate is

 kappa_tan ZM-C qa Z^2 zeta
 =8C alpha M/(nu^2 den^2) * [
   den^2(E0 Z-M^2)+M zeta(M zeta-nu^2Z^2)
                         +M^2(den^2-zeta^2)].

Every bracket is nonnegative on the SAME actual state. The zero fluid
is separate; at Q=0 set the following normalized rate to zero.

The nonnegative bank B_tan=kappa_tan E(t)/(2nu) obeys
 B_tan_prime+[qa(T_a-nuD_a)]_+/Q<=0.                  (B)
Thus it pays a finite ORIGINAL amount of positive LOGARITHMIC tangent
amplification. This is not an absolute bound on unnormalized tangent work
if the critical stock itself grows through another source.

2. Keep the exact remaining nonlinear-minus-temporal action gap.
For nonzero original data and prescribed H>0 choose ONCE
 alpha=3zeta0/M0+nu/H,
 kappa=kappa_tan+2^36 Z0/nu^3,
 w=exp[kappa E/(2nu)], J_a=wQ.
All constants are finite from full original data and the fixed domain.
The original term in kappa is retained; any kappa>=kappa_tan suffices.
The complete physical balance and(T) give

 J_a_prime+nu w(qM L+qa D_a)
                  <=w qM(Y-zeta)/nu.                 (C)

Initially J_a(0)<=3M0 exp[kappa E0/(2nu)]; J_a>=M>=0.
The former tangent-renewal term is paid by a finite original
amplification factor. The SIGNED right side is still OPEN for arbitrary
data. Bounding it by an uncontrolled future supremum is forbidden.
In particular, B does not already pay the whole regularity problem.

An alternative sufficient remaining target is an ORIGINAL finite bound
on int [qM(Y-zeta)/nu]_+/Q, uniformly over every same-datum prefix<=H.
If that bound is G0, Gronwall gives, at each such endpoint t,
 M(t)+nu int_0^t L <=3M0 exp[kappa E0/(2nu)+G0].        (D)
The negative temporal action remains INSIDE the positive part. If using
the weaker signed weighted price int w qM(Y-zeta)/nu<=B0 instead, retain
that signed history and use J_a(0)+B0 in the existing consumer.
No such ORIGINAL gap bound is proved here. The known critical-history
to order-one continuation implications are reused, not newly certified.

Across a seam carry u,a, the original alpha,kappa and previous expenditure.
The tangent amplification factors multiply as
 exp[kappa(E(s)-E(t))/(2nu)], with total at most exp[kappa E0/(2nu)].
Do not reset E0 at each segment. Actual unforced lift compatibility
requires BOTH a0=nuDelta u0+N(u0) and a_t=nuDelta a+DN(u)[a]; a homogeneous
tangent equation alone can conceal a constant force residual.

The exact energy/tangent algebra and a comparable Sobolev estimate may
also hold in some averaged models. This component is not the decisive
Tao-model filter. The remaining gap still requires the actual geometry,
pressure and shared phases. Whole-space NS scaling preserves the
dimensionless original amplification; fixed-torus doubling retains the
entire uncontrolled problem and does not discharge the gap.
"""

import json
import sympy as s
import frozen_transport_reserve as fr
import material_fine_pressure as mf
import material_observer_deformation as observer
import current_spectrum_renewal as current

f = fr.f
require, zero = observer.require, observer.zero


def positive_certificate():
    M, zeta, alpha, E0, Z, nu, S = s.symbols('M zeta alpha E0 Z nu S', positive=True)
    den = zeta+alpha*M
    Q = M+8*M*zeta/den
    qM, qa = s.diff(Q, M), s.diff(Q, zeta)
    zero(qM-1-8*zeta*zeta/den**2, 'same actual critical derivative weight')
    zero(qa-8*alpha*M*M/den**2, 'same actual saturating action weight')
    zero(M*qM+zeta*qa-Q, 'keep the joint homogeneity of the derivative weights')
    zero(qM*M-qa*zeta-M*(alpha*M-3*zeta)**2/den**2, 'joint elasticities remain coupled')
    C = 27*S**6/nu**3
    kappa = 216*S**6*alpha*E0/nu**5
    certificate = 8*C*alpha*M/(nu**2*den**2)*(den**2*(E0*Z-M*M)
                  +M*zeta*(M*zeta-nu**2*Z**2)+M*M*(den**2-zeta*zeta))
    zero(kappa*Z*M-C*qa*Z*Z*zeta-certificate, 'entire nonnegative tangent-payment certificate')
    zero(den**2-zeta*zeta-alpha*M*(2*zeta+alpha*M), 'last certificate term is nonnegative')
    zero(kappa*Z*Q-C*qa*Z*Z*zeta-certificate-kappa*Z*(Q-M), 'coercive Q pays the same complete block')
    zero(kappa*E0/(2*nu)-108*S**6*alpha*E0**2/nu**6, 'explicit finite original logarithmic amplification price')
    M0, z0, H = s.symbols('M0 z0 H', positive=True)
    alpha0 = 3*z0/M0+nu/H
    Q0 = Q.subs({M: M0, zeta: z0, alpha: alpha0}, simultaneous=True)
    zero(3*M0-Q0-2*nu*M0*M0/(4*H*z0+nu*M0), 'finite original initial stock')
    x, b = s.symbols('x b', nonnegative=True)
    zero(nu*x**4-b*x**3+27*b**4/(256*nu**3)
         -(4*nu*x-3*b)**2*(16*nu**2*x*x+8*nu*b*x+3*b*b)/(256*nu**3),
         'reuse the exact full tangent Young constant')
    return dict(tangent_coefficient='216 S_D^6 alpha E0 / nu^5',
                exact_nonnegative_certificate=True, both_actual_Gram_constraints_required=True,
                no_future_enstrophy_cap_or_amplitude_smallness=True,
                new_initial_parameter='alpha=3zeta0/M0+nu/H fixed once',
                original_stock_upper='3M0 exp[kappa E0/(2nu)]',
                original_log_amplification_price='108 S_D^6 alpha E0^2 / nu^6',
                domain_Sobolev_constant_fixed_not_fitted_to_trajectory=True)


def full_balance_and_composition():
    M, zeta, E, alpha, nu, kappa, Z, L, Da, Ta, gap = s.symbols(
        'M zeta E alpha nu kappa Z L Da Ta gap', positive=True)
    Q = M+8*M*zeta/(zeta+alpha*M)
    qM, qa = s.diff(Q, M), s.diff(Q, zeta)
    Qprime = qM*(gap-nu*L)+qa*(Ta-2*nu*Da)
    w = s.exp(kappa*E/(2*nu))
    Jprime = w*Qprime+s.diff(w, E)*(-2*nu*Z)*Q
    zero(Jprime+nu*w*(qM*L+qa*Da)-w*qM*gap
         -w*(qa*(Ta-nu*Da)-kappa*Z*Q), 'full physical balance with only the signed gap remaining')
    e0, es, et = s.symbols('E0 Es Et', nonnegative=True)
    zero(kappa*(e0-et)/(2*nu)-kappa*(e0-es)/(2*nu)-kappa*(es-et)/(2*nu),
         'the energy clock composes without resetting the original datum')
    t = s.symbols('t', real=True)
    energy = s.Function('energy')(t)
    bank = kappa*energy/(2*nu)
    zero(s.diff(bank, t).subs(s.diff(energy, t), -2*nu*Z)+kappa*Z,
         'one nonnegative actual energy bank pays normalized tangent production')
    return dict(remaining_signed_price='integral w qM (Y-zeta)/nu',
                alternative_log_price='integral [qM(Y-zeta)/nu]_+ / Q',
                logarithmic_tangent_cost_upper='kappa_tan E0/(2nu)',
                finite_original_tangent_amplification=True,
                absolute_unnormalized_tangent_work_original_bounded=False,
                complete_arbitrary_data_action_gap_payment='OPEN',
                fixed_original_parameters_and_spent_resources_carried_at_seams=True)


def actual_tangent_fixture(u, nu, label):
    u = [{k: f.QQ_I.convert(value) for k, value in row.items()} for row in u]
    jets, pressures = fr.velocity_time_jets(u, nu, 2)
    a, a_t = jets[1:3]
    N = current.nonlinear(u)
    DN = current.tangent(u, a)
    fr.equal(a, fr.add(fr.scale(nu, fr.lap(u)), N), 'actual tangent includes all NS pressure inputs')
    fr.equal(a_t, fr.add(fr.scale(nu, fr.lap(a)), DN), 'actual homogeneous tangent equation with compatible initial residual')
    E, M, Z, L = [current.moment(u, j) for j in range(4)]
    zeta, Da = current.moment(a, -1), current.moment(a, 1)
    Y = current.moment(N, -1)
    Ta = 2*current.sobolev_pair(a, DN, -1)
    zero(current.sobolev_pair(u, a, 0)+nu*Z, 'unforced physical dissipation pairing')
    require(current.enclosure(E*Z-M*M)[0] >= 0, 'complete current interpolation Gram constraint')
    require(current.enclosure(zeta*M-nu*nu*Z*Z)[0] >= 0, 'complete actual velocity-tangent Gram constraint')
    zero(2*current.sobolev_pair(a, a_t, -1)+2*nu*Da-Ta, 'all actual tangent renewal remains in the budget')
    Mprime = 2*current.sobolev_pair(u, a, 1)
    zero(Mprime+nu*L-(Y-zeta)/nu, 'the exact nonlinear-minus-temporal action gap is still present')
    return dict(label=label, nu=str(nu), velocity_modes=len(fr.modes(u)),
                actual_tangent_modes=len(fr.modes(a)), pressure_modes=[len(row) for row in pressures],
                exact_unforced_tangent_and_two_Gram_constraints=True,
                full_transport_deformation_and_pressure_retained=True,
                physical_gap_sign=bool(current.enclosure((Y-zeta)/nu)[0] > 0),
                fixture_only_not_a_whole_history_payment=True)


def physical_fixtures_and_scaling():
    b, d = observer.shapes()
    cyclic = current.seed(current.Q(1))
    csr = [current.harmonic((0, 0, 1), 'cos'),
           f.add(current.harmonic((3, 0, 0)), current.harmonic((0, 0, 1))),
           f.add(current.harmonic((0, 4, 0), 'cos'), f.scale(-1, current.harmonic((3, 4, 0), 'cos')))]
    tests = [actual_tangent_fixture(cyclic, s.Rational(2, 3), 'cyclic parents'),
             actual_tangent_fixture(fr.add(b, fr.scale(s.Rational(1, 4), d)), s.Rational(3, 7),
                                    'geometric-receiver parents'),
             actual_tangent_fixture(fr.scale(512, csr), s.Integer(1), 'large interacting parents')]
    require(tests[-1]['physical_gap_sign'], 'the new tangent payment does not eliminate the positive remaining gap')
    lam, alpha, E0, nu = s.symbols('lambda alpha E0 nu', positive=True)
    kappa = 216*alpha*E0/nu**5
    kappa_scaled = 216*(lam*lam*alpha)*(E0/lam)/nu**5
    zero(kappa_scaled-lam*kappa, 'whole-space original coefficient has the required NS scaling')
    zero(kappa_scaled*(E0/lam)-kappa*E0, 'whole-space original amplification exponent is critical')
    return dict(actual_NS_fixtures=tests, R3_original_amplification_scaling_verified=True,
                fixed_torus_doubling_removes_uncontrolled_gap=False,
                full_NS_lift_requires_zero_initial_force_residual=True,
                tangent_algebra_alone_excludes_Tao_averaged_models=False)


def main():
    print(json.dumps(dict(certificate=positive_certificate(), budget=full_balance_and_composition(),
                         physical=physical_fixtures_and_scaling(),
                         result='all-prefix original-data normalized tangent-production payment; signed action gap OPEN',
                         arbitrary_data_NS_regularity='OPEN', new_Lean_declarations=0, new_axioms=0,
                         new_numerical_NS_histories=0), indent=2, sort_keys=True))


if __name__ == '__main__':
    main()
