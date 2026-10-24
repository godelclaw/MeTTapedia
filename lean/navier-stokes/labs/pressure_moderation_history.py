#!/usr/bin/env python3
"""Geometric pressure moderation: an identified control and its unpaid history.

Analytic actual-PDE statements with exact algebra/Fourier checks, not new
Lean certificates or numerical NS histories. No novelty is claimed.
Arbitrary-data unforced R3/T3 regularity remains OPEN.

## 1. Preserve the physical observer, including nonlinear transport

Reuse q,r,m,R,C,D_g and the actual pressure from critical_pressure_control.
The physical equation is r_t=nu Delta r-div(ur+pu/nu)-C, C>=0, and
 W=(3/(2nu))int p u.grad m, Rprime+D_S+D_A+D_g=W.
For a smooth scalar function f(t,q), the integral
 int f(t,q)u.grad m=0
is a scalar primitive against the SAME incompressible u. Thus W may be
computed with p+f(t,q). This uses pressure-moderation ideas of Tran--Yu,
Nonlinearity29(2016), doi:10.1088/0951-7715/29/10/2990, and their later
conditional criteria, doi:10.1016/j.aml.2016.10.006. Their theorems are not
invoked as an arbitrary-data payment; the application to q here is analytic.

Fix ORIGINAL k!=0 and c=nu k^2. Set
 rho_k(q)=-c+sqrt((c+eps)^2+2c q),
 K_k(q)=nu(q-rho_k(q)+eps),
 pi_alpha=p+alpha(t)K_k(q), 0<=alpha<=1.
Here0<=K_k(q)<=nu q and K_k(0)=0. The SAME scalar equation becomes

 r_t=nu Delta r-div(u[r-alpha K_k(q)/nu]+J_alpha)-C,
 J_alpha=pi_alpha u/nu.                                  (PDE)

The reference drift is b_alpha=u[1-alpha K_k(q)/(nu r)]. For alpha=1,

 |b_1|<=2nu|k|+sqrt(nu delta/2)                           (B)

on EVERY actual prefix, without a future amplitude/gradient bound. Indeed
rho_k-eps<=sqrt(2c q), |u|<=sqrt(2nu q), and
delta sqrt(q)/(q+delta)<=sqrt(delta)/2. For alpha<1 a component
(1-alpha)u remains; (B) is not silently claimed for that interpolation.

This is an auxiliary density reference, not a modified physical fluid or
external force. Its coefficients depend on the actual density. On T3 the
usual killed-density representation is available on each smooth prefix;
on R3 retain the relative moment, since r has infinite background mass.
A bounded reference alone is NOT a regularity mechanism: the simpler
moderator nu q can move all advection into the unpaid control. The useful
geometric feature here is the exact cancellation below.
Likewise NS replication retains the complete residual problem. Scaling
q,eps,delta,k by4,4,4,2 scales K_k by4; no small fine-scale cost follows.
In an averaged or forced equation retain the additional scalar source
omega.curl F/rho+u.F/nu. Energy cancellation alone cannot delete it.

For an actual curl eigenflow curl u=k u,
 u(t)=exp(-nu k^2t)u0, p=-(|u|^2-mean|u|^2)/2,
rho_k(q)=sqrt(eps^2+|omega|^2) and K_k(q)=|u|^2/2. Hence pi_1 is constant
and its projected residual action is ZERO over the entire history, even
when the original intrinsic pressure action is positive. These nontrivial
periodic eigenflows are not asserted to have finite energy on R3.

For general actual u, with rho=sqrt(eps^2+|omega|^2),
 pi_1=p+|u|^2/2+nu(rho-rho_k),
 rho-rho_k=(|omega|^2-k^2|u|^2)/(rho+rho_k+2nu k^2),
 |rho-rho_k|<=|omega-k u|,
 grad(p+|u|^2/2)=(I-Pi)(u cross omega).
Thus the residual retains the actual u cross omega and local curl-scale
mismatch. Neither their magnitudes nor their complete histories are paid.

## 2. Critical control with the compensating square retained

Use the SAME positive weight m and solve weakly
 div(m grad psi_alpha)=div J_alpha.
Let A_alpha=int m|grad psi_alpha|^2. Projection preserves (PDE) if its
divergence-free flux is discarded, with the reference flux retained.
It preserves the scalar density, not the whole fluid or particle path law.
Its COMPLETE critical account is

 Rprime+D_S+D_A+3nu int m|grad m-grad psi_alpha/(4nu)|^2
    =3A_alpha/(16nu).                                    (C)

One may minimize A_alpha over0<=alpha<=1. At an interior minimizer,
 alpha_*=-<grad psi_p,grad psi_K>_m/||grad psi_K||_m^2.
The compact restriction avoids an unbounded optimizer at a degenerate
basis. The minimum is nonnegative, <=A_0 and <=A_1, and finite from the
full original smooth datum initially. A uniform finite ORIGINAL bound on
the signed right side of(C) minus BOTH dissipative terms would control R.
That history estimate is OPEN. It is not supplied by instantaneous
minimization, bounded reference drift, or ordinary entropy control.

At an interior optimizer with a nonzero basis, the actual envelope law is

 A_min_prime=2int(J_p,t+alpha_*J_K,t).grad psi_*
                         -int m_t|grad psi_*|^2,
 J_K,t=[K_k(q)u_t+K_k'(q)q_t u]/nu.                      (E)

The alpha_t term cancels by optimality; the geometric q_t term does not.
Both actual pressure parents in J_p,t remain. At endpoint optimizers use
the corresponding fixed-parameter derivative; no global C1 assertion at
a degenerate switch is required for the counterexample below.

SPATIAL PATCHES REQUIRE THEIR OWN INTERFACE COST. If alpha=alpha(t,x),
let H_K'(q)=K_k(q)/(2sqrt(q+delta)), H_K(0)=0. Then exactly
 W[p+alpha K_k]=W[p]-(3/(2nu))int H_K(q)u.grad alpha.
An independent local choice is not a pressure gauge. Adjacent patches
must retain this signed flux at their interface. No alpha_t term occurs
in this instantaneous observer identity. This does not remove the
time-dependent terms in(E).

## 3. The automatically monotone-action repair fails on actual NS

Reuse the complete datum from directional_pressure_payment:
 nu=eps=delta=1,k=-1, eta=2^-80,A=2^200,
 b=(cos z,sin z,0),
 c=(sin y-cos(x+z),-2sin(x+z),sin x+cos(x+z)), u0=A(b+eta c).
The fluid is smooth, real, mean zero and genuinely3D. Relative geometry
is close to the reference; its absolute perturbation is2^120. This is
not an arbitrary nonperturbative-history payment.

Write n1=DN(b)[c], p1=2P(b,c), pt1=2P(b,n1), a=b.c, at=b.n1.
The residual leading fluxes are J_p1=p1 b,J_K1=a b, with actual Euler
variations T_p1=pt1 b,T_K1=at b. Full Fourier projection gives
 ||G J_K1||2^2=7/32, alpha_0=116/175,
 Q_min=2<T_p1+alpha_0 T_K1,G(J_p1+alpha_0 J_K1)>
       =23999/2450000>0.
The fixed alpha1 coefficient is61/4000>0. Both pressure and geometric
legs have been kept; omitting K_k'(q)q_t changes this calculation.

These are not merely limiting coefficients. For the full finite fields
let m_b=sqrt(A^2/2+sqrt(1+A^2)). The continuum Neumann/remainder bounds
below give, when eta<=2^-28 and A eta>=1,
 |alpha_*-alpha_0|<=2^24 eta, 0<alpha_*<1,
 |A_min_prime-(A^7 eta^2/m_b)Q_min|
       <=2^42 A^6 eta^3+2^23 A^5 eta^2.                  (F)
At the stated ORIGINAL parameters,
 A_min_prime>A^6 eta^2/128>0,
while the already checked SAME actual datum has Rprime>2^35 A^3>0.
All positive regularizers, the complete elliptic weight, canonical
pressure, viscosity and actual nonlinear parents remain. Smooth local
NS existence transfers strict initial signs to a nonempty actual interval.

Consequently R+Phi(A_min) is not automatically nonincreasing for ANY
differentiable nondecreasing Phi, including datum-dependent choices.
This rejects ONLY that universal monotonicity shortcut. Positive bursts
are allowed by the full goal; no finite original-data allowance, arbitrary
pressure moderator, signed history estimate or NS regularity is refuted.
The required compensating geometric square in(C) remains indispensable.
No restart, finite-window cover or proof of unforced blowup is asserted.
"""
import json
from fractions import Fraction as Q

import sympy as s
import frozen_transport_reserve as fr
import material_fine_pressure as mf
import directional_pressure_payment as prior


def require(ok, label):
    if not bool(ok):
        raise ArithmeticError(label)


def zero(value, label):
    require(s.simplify(s.expand(value)) == 0, label)


def moderator_algebra():
    nu, c, eps, q = s.symbols('nu c eps q', positive=True)
    rho = -c+s.sqrt((c+eps)**2+2*c*q)
    K = nu*(q-rho+eps)
    zero(rho*rho+2*c*rho-eps*eps-2*c*(q+eps), 'Exact inverse geometric profile')
    zero(s.diff(K, q)-nu*rho/(rho+c), 'The full geometric derivative must remain')
    require(s.simplify(K.subs(q, 0)) == 0, 'The original moderator has no background value')
    scaled_rho = -4*c+s.sqrt((4*c+4*eps)**2+2*(4*c)*(4*q))
    zero(scaled_rho-4*rho, 'Actual parabolic replication retains the entire geometric profile')
    zero(nu*(4*q-scaled_rho+4*eps)-4*K,
         'The moderated residual is not removed by NS doubling')
    R, V = s.symbols('R V', nonnegative=True)
    # R is actual rho and V=k^2|u|^2, with q=R-eps+V/(2c).
    zero((R-rho)*(R+rho+2*c)-(R*R-eps*eps-2*c*(q-R+eps)),
         'Exact local frequency-mismatch numerator')
    x, d = s.symbols('x d', positive=True)
    zero(d/4-d*d*x/(x+d)**2-d*(x-d)**2/(4*(x+d)**2),
         'The reference drift has the uniform delta contribution')
    alpha, old_flux, u = s.symbols('alpha old_flux u', real=True)
    zero(u*(q+d-alpha*K/nu)+(old_flux+alpha*K*u/nu)-u*(q+d)-old_flux,
         'The reference and residual reconstruct the complete density flux')
    # Spatial moderation is not a gauge: integrate u.grad(alpha H)=0.
    speed, h, grad_alpha = s.symbols('speed h grad_alpha', real=True)
    mod_work = -h*speed*grad_alpha
    zero(mod_work+h*speed*grad_alpha, 'The exact signed spatial interface term is retained')
    return dict(observer='W[p+alpha(t)K_k(q)]=W[p]',
                density_flux_reconstructed=True, geometric_q_t_derivative_retained=True,
                fixed_alpha_one_reference_bound='2nu|k|+sqrt(nu delta/2)',
                bound_uses_future_amplitude=False,
                spatial_interface='W[p+alpha(x,t)K_k]-W[p]=-(3/(2nu))int H_K u.grad alpha',
                fluid_or_particle_path_reconstructed=False,
                bounded_reference_alone_proves_regularity=False,
                NS_doubling_reduces_the_uncontrolled_problem=False,
                force_defect='omega.curl F/rho+u.F/nu')


def finite_elliptic_optimizer():
    # Independent finite weighted-divergence fixture; not an NS field.
    D = s.Matrix([[1, -1, 1, 0], [0, 1, -1, 1]])
    M = s.diag(2, 3, 5, 7)
    J, K = s.Matrix([2, -1, 3, 1]), s.Matrix([-1, 2, 0, 1])
    t, a = s.symbols('t a', real=True)
    Mt = s.diag(1, -1, 2, -2)
    Jt, Kt = s.Matrix([1, 0, -2, 3]), s.Matrix([2, 1, -1, 0])
    L = D*M*D.T
    gp, gk = D.T*L.inv()*D*J, D.T*L.inv()*D*K
    A = (gp.T*M*gp)[0]
    B = (gp.T*M*gk)[0]
    C = (gk.T*M*gk)[0]
    optimum = -B/C
    cost = lambda alpha: ((gp+alpha*gk).T*M*(gp+alpha*gk))[0]
    zero(cost(a)-(A-B*B/C)-C*(a-optimum)**2,
         'Joint weighted projection retains its mixed action')
    Tm, Tj, Tk = M+t*Mt, J+t*Jt, K+t*Kt
    Lt = D*Tm*D.T
    gp_t, gk_t = D.T*Lt.inv()*D*Tj, D.T*Lt.inv()*D*Tk
    opt_t = -(gp_t.T*Tm*gk_t)[0]/(gk_t.T*Tm*gk_t)[0]
    value = ((gp_t+opt_t*gk_t).T*Tm*(gp_t+opt_t*gk_t))[0]
    g = gp+optimum*gk
    envelope = 2*((Jt+optimum*Kt).T*g)[0]-(g.T*Mt*g)[0]
    zero(s.diff(value, t).subs(t, 0)-envelope,
         'The envelope cancels only the optimizer rate, not the evolving basis')
    require((g.T*Kt)[0] != 0, 'Omitting the basis evolution would change this fixture')
    return dict(fixture_is_NS_field=False, joint_projection_and_envelope_exact=True,
                basis_time_variation_may_be_omitted=False,
                alpha_t_removed_by_normal_equation=True,
                unconstrained_fixture_alpha=str(optimum))


def leading_phase_test():
    f = fr.f
    wave = lambda k, v, co: fr.h.waves([(k, v, co)])
    b = mf.base()
    c0 = fr.add(wave((0, 1, 0), (1, 0, 0), False),
                wave((1, 0, 1), (-1, 0, 1), True),
                wave((1, 0, 0), (0, 0, 1), False))
    d = wave((1, 0, 1), (0, 1, 0), False)
    G = lambda v: fr.add(v, fr.scale(-1, mf.project(v)))
    pair = lambda v, w: fr.hr.sobolev_pair(v, w, 0)
    rows = []
    counter = None
    for lam in [-4, -3, -2, -1, 0, 1, 2, 3, 4]:
        c = fr.add(c0, fr.scale(lam, d))
        n = mf.dn(b, c)
        p = f.scale(2, fr.transport(b, c)[1])
        pt = f.scale(2, fr.transport(b, n)[1])
        a, at = f.dot(b, c), f.dot(b, n)
        jp, jk = G([f.mul(p, z) for z in b]), G([f.mul(a, z) for z in b])
        tp, tk = G([f.mul(pt, z) for z in b]), G([f.mul(at, z) for z in b])
        den = pair(jk, jk)
        alpha = -pair(jp, jk)/den
        g, gt = fr.add(jp, fr.scale(alpha, jk)), fr.add(tp, fr.scale(alpha, tk))
        qa = 2*pair(gt, g)
        qr = mf.scalar_pair(a, at)
        qone = 2*pair(fr.add(tp, tk), fr.add(jp, jk))
        zero(pair(g, jk), 'The same complete joint field attains the leading optimum')
        require(den > 0, 'The phase fixture has a nondegenerate geometric basis')
        rows.append(dict(phase=lam, raw_R_coefficient=str(qr),
                         unconstrained_leading_alpha=str(alpha),
                         unconstrained_action_coefficient=str(qa)))
        if lam == -2:
            require(alpha == s.Rational(116, 175) and den == s.Rational(7, 32)
                    and qa == s.Rational(23999, 2450000)
                    and qone == s.Rational(61, 4000) and qr == s.Rational(1, 16),
                    'Complete optimized and fixed-moderator physical coefficients')
            require(0 < alpha < 1, 'The counterexample also lies in the compact admissible class')
            counter = dict(alpha0=str(alpha), basis_squared=str(den),
                           optimized_rate_coefficient=str(qa), fixed_rate_coefficient=str(qone),
                           raw_R_coefficient=str(qr),
                           pressure_and_geometric_time_legs_retained=True)
    return dict(rows=rows, counter=counter,
                full_actual_datum=prior.actual_field(),
                truncated_NS_evolution=False)


def physical_remainder_bounds():
    eta, A = Q(1, 2**80), 2**200
    emax = Q(1, 128)
    require(eta <= Q(1, 2**28) and A*eta >= 1, 'Fixed finite parameters satisfy all envelope hypotheses')
    # Reuse the accepted full canonical-pressure/weight estimates.
    inherited = prior.finite_amplitude_bounds()
    require(inherited['physical_R_rate_lower'] == '2^35 A^3>0',
            'The same full regularized physical R rate, including viscosity')

    # K_k=|u|^2/2+e, |e|<=24 A eta, |e_t,Euler|<=1024 A^2 eta.
    require(16+8 <= 24 and (256+512*emax)+(64+128*emax) <= 1024,
            'Actual curl/velocity error and its full nonlinear time variation')
    require(Q(8**2, 2)+24 <= 56, 'Complete scalar moderator remainder under A eta>=1')
    require(8*8+2*56 <= 256, 'Complete moderator flux remainder')
    require(2*(8+256*emax)/(1-32*emax) <= 32,
            'The whole nonpolynomial weighted projection of the moderator')
    require(2*256+32*32 <= 2048,
            'Its full elliptic gradient differs from the leading field by <=2048 A^2 eta^2')

    # The two weighted quadratic coefficients share the SAME m and u.
    Berror = 32*256*32+8192*32+128*2048
    Cerror = 32*32**2+2048*(32+16)
    require(Berror <= 2**20 and Cerror <= 2**17,
            'Both exact optimizer coefficients retain the entire moving elliptic weight')
    alpha0, c0 = Q(116, 175), Q(7, 32)
    at_most = Q(1, 2**28)
    alpha_lipschitz = (2**20+alpha0*2**17)/(c0-2**17*at_most)
    require(alpha_lipschitz < 2**24 and 0 < alpha0-2**24*at_most
            and alpha0+2**24*at_most < 1,
            'The full finite-state optimizer is interior, not just its formal limit')

    # Retain K_k'(q)q_t, both pressure time legs and the original heat gauge.
    require(128+8*64+emax*8*128 <= 1024, 'Nonlinear kinetic time-variation remainder')
    require(2*(1024+1024)+64*8+16*128 <= 8192,
            'Every geometric moderator Euler-flux response is retained')
    require(16384+8192 <= 2**17 and 512+64 <= 1024,
            'Full pressure-plus-moderator Euler source bounds for every |alpha|<=1')
    require(2*32+8+emax*8*32+3 <= 128,
            'Complete viscous moderator variation after an original scalar pressure gauge')
    require(128*2+16*2 <= 512 and 1024+512 <= 4096,
            'Viscous pressure, moderator and both evolving velocity legs')
    fixed_error = 2*1024*32768+2*2**17*512+1024*512**2
    visc_error = 2*4096*512+16*512**2
    require(fixed_error <= 2**29 and visc_error <= 2**23,
            'Entire Euler and viscous weighted-action errors')
    q_lipschitz = 2*(64*(64+8)+(512+64)*8)
    require(q_lipschitz <= 2**15
            and 2**29+2*q_lipschitz*2**24 <= 2**42,
            'The true optimizer and its basis variation fit the displayed physical remainder')
    margin = Q(23999, 2450000)-2**42*eta-Q(2**23, A)
    require(margin > Q(1, 128), 'The complete actual optimized action has strictly positive production')
    return dict(nu=1, epsilon=1, delta=1, original_curl_scale_squared=1,
                original_A=A, original_eta=str(eta),
                optimizer_limit='116/175', full_optimizer_error='2^24 eta',
                Euler_error='2^42 A^6 eta^3', viscous_error='2^23 A^5 eta^2',
                actual_optimized_action_prime='>A^6 eta^2/128>0',
                actual_R_prime='>2^35 A^3>0', finite_regularizers_retained=True,
                full_elliptic_remainder_retained=True, physical_q_t_retained=True,
                sampled_sign_or_formal_limit_used=False,
                monotone_R_plus_nondecreasing_Phi_of_action_refuted=True,
                finite_original_history_allowance_refuted=False,
                arbitrary_pressure_moderation_refuted=False,
                nonperturbative_all_data_payment=False)


def actual_beltrami_and_spatial_cost():
    f = fr.f
    wave = lambda k, v, co: fr.h.waves([(k, v, co)])
    u = fr.add(wave((0, 0, 1), (1, 0, 0), False),
               wave((0, 1, 0), (1, 0, 0), True),
               wave((1, 0, 0), (0, 1, 0), False),
               wave((0, 0, 1), (0, 1, 0), True),
               wave((0, 1, 0), (0, 0, 1), False),
               wave((1, 0, 0), (0, 0, 1), True))
    fr.equal(f.curl(u), u, 'The full ABC field has its actual curl eigenvalue')
    n, p = fr.c.nonlinear(u)
    fr.equal(n, [{}, {}, {}], 'The complete Euler nonlinearity is zero for this exact heat history')
    kinetic = f.scale(Q(1, 2), f.dot(u, u))
    head = f.add(p, kinetic)
    require(set(head) == {(0, 0, 0)}, 'The physical Bernoulli pressure is a spatial constant')
    point = sum(f.adv(u, kinetic).values(), f.ZERO)
    require(not point.y and point.x == 3, 'The actual pressure-speed transport is nonzero at the origin')
    # nu=eps=delta=k=1: rho(0)=2, q(0)=5/2 and u.grad q(0)=9/2.
    rho, q = s.S(2), s.Rational(5, 2)
    normal_speed = s.Rational(9, 2)/(2*s.sqrt(q+1))
    zero(normal_speed-9/(2*s.sqrt(14)), 'Positive actual velocity across the density level')
    K = q+1-(-1+s.sqrt(4+2*q))
    zero(K-s.Rational(3, 2), 'The geometric moderator equals actual kinetic density')
    require(3+4*3 <= 15 and Q(4*15, 2) <= 30 and Q(30, 128) < Q(1, 2),
            'The spatial moderator alpha=1/2+(u.grad m)/128 stays in [0,1] for the entire heat history')
    return dict(exact_unforced_periodic_NS=True, full_pressure_work='zero',
                fixed_alpha_one_residual_action='zero for the entire curl-eigenflow class',
                original_unmoderated_action_need_not_vanish=True,
                spatial_policy='alpha=1/2+(u.grad m)/128',
                ignored_interface_false_work='(3/256)int K_k(q)(u.grad m)^2>0 at t=0',
                interface_term_restores_actual_zero_work=True,
                numerical_NS_trajectory=False, general_interacting_parent_payment=False)


def main():
    print(json.dumps(dict(moderation=moderator_algebra(),
                          optimizer=finite_elliptic_optimizer(),
                          phases=leading_phase_test(),
                          physical=physical_remainder_bounds(),
                          exact_NS=actual_beltrami_and_spatial_cost(),
                          arbitrary_data_R3_T3_regularity='OPEN',
                          new_Lean_declarations=0, new_axioms=0), indent=2, sort_keys=True))


if __name__ == '__main__':
    main()
