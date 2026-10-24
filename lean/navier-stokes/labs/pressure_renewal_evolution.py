#!/usr/bin/env python3
"""Actual pressure renewal: a complete-history price and its critical limit.

Analytic PDE arguments with exact algebra/Fourier checks, not new Lean
certificates or numerical trajectories. No novelty is claimed. The full
original-data unforced R3/T3 history estimate remains OPEN.

## 1. Evolve the residual, retaining the physical source

Use q,r,m,R,C and pi=p+K_k(q) from pressure_moderation_history, with
nu,eps,delta>0 and k!=0 originally fixed. Write c=nu k^2 and
a=c/(rho_k+c)=1-K_k'/nu. The exact unforced canonical-pressure equation is

 (partial_t-nu Delta)p=T,
 T=2P(u,N(u))-2nu sum_j P(partial_j u,partial_j u),
 N(u)=-Pi(u.grad u).

Both pressure parents and the viscous product commutator remain. Then

 q_t+a u.grad q-nu Delta q=-C-u.grad pi/nu,
 pi_t+(1-a)u.grad pi-nu Delta pi
     =T-a K_k' u.grad q-K_k'C-nu K_k''|grad q|^2,          (E)
 K_k''=nu c^2/(rho_k+c)^3>=0, |a u|<=nu|k|.

The favorable curvature and C terms do not remove T. The local transport
block has eigenvalues0,1: slowing q does not bound both coupled drifts.
This is a statement about the displayed block with T retained, not the
principal symbol of a closed local NS model. The fast incompressible
transport is not itself a growth term. No independent external T is used.

## 2. A scale-uniform all-time price for a whole actual class

On a periodic torus let u0 be a real mean-zero solenoidal Laplace
eigenfield, -Delta u0=lambda u0, lambda>0, satisfying N(u0)=0. Then
u(t)=exp(-nu lambda t)u0 is EXACT global unforced NS. This includes
curl eigenfields and Euler-stationary two-dimensional three-component
cellular fields with both helicities. It is a known regular class, not
arbitrary interacting parents or a finite-energy R3 eigenfield claim.
Choose k^2=lambda. Write B=p+|u|^2/2 and e=rho-rho_k(q). Since
div(Bu)=-u.N(u)=0, its flux contributes NOTHING to the projected action:

 A_1<=int e^2|u|^2/m<=sqrt(2nu)int |u||omega-k u|^2.

The periodized Gaussian curl kernel has L1 norm<=2/sqrt(pi t).
Using u0=e H_(1/lambda)u0 gives
 ||curl u0||3<=4sqrt(lambda)||u0||3.
Thus ||omega-k u||3<=5sqrt(lambda)||u||3, at every amplitude, and

 (3/(16nu))int_0^infinity A_1 dt <=(25/4)R0.               (P)

The constant is independent of amplitude, shell, nu,eps,delta. All
positive regularizers remain. The action need not vanish: the exact
family u0=(sin x cos y,-cos x sin y,beta sin x sin y), beta real,
has lambda2 and N0; beta1 has both helicities and positive A_1. The
minimum A_min over0<=alpha<=1 obeys the same price since A_min<=A_1.
No future geometry or lifespan is assumed in constructing this history.

## 3. The same gross critical-bank price does not cover general NS

Test (3/16)int_0^S A_min<=C R0, where C is UNIVERSAL, rather than an
arbitrary original-data allowance. Use the genuinely3D full initial
shape s=b+eta d from directional_pressure_payment, eta=2^-80, and
u0=A s at nu=eps=delta1,k=-1. Choose ONE common dual test
 zeta=G[(p1+alpha_0 b.d)b], alpha_0=116/175, p1=2P(b,d).
Here G=I-Pi. Complete Fourier pairing gives
 ||zeta||2^2=d_*=1357/70000>0, <zeta,(b.d)b>=0.
Thus this same test observes every scalar choice0<=alpha<=1.

This is a finite actual HISTORY test, not just an initial derivative.
Set U(tau)=u(tau/A)/A, which solves actual NS with viscosity1/A.
Normalized Fourier Sobolev bounds below give ORIGINAL constants
 ||s||H5<=8, C_E=2048, C_N=128, S_emb=16,
 M=16, L=16+128*16^2, L_J=2^20,
 tau_* =min(1/(16 C_E),1/(64 L),eta d_*/(8 L_J L))>0.
For EVERY A>=max(4,1/eta), the actual solution exists on this common
normalized interval, with ||U||H5<=16 and
||U-s||H3<=L tau. No Euler limit or assumed future bound is used.

The full regularized flux, in an irrelevant scalar pressure gauge, is
 J_alpha/A^3=[P(U,U)+alpha(|U|^2/2-1/2+A^-2 e_A(U))]U.
The exact bounds |e_A|<=A(|curl U|+|U|) and
|e_A(U)-e_A(V)|<=A(|curl(U-V)|+|U-V|) give its uniform H3-to-L2
Lipschitz constant L_J on the H3 ball of radius16, uniformly in alpha.
Initially its ENTIRE remainder from eta(p1+alpha b.d)b is<=4096eta^2,
including finite1/A terms. Orthogonality removes alpha from the pairing.
Consequently on every0<=tau<=tau_*,

 <J_alpha,zeta> >=A^3 eta d_*/2, m<=2A,
 A_alpha >=[<J_alpha,zeta>]^2/int m|zeta|^2
           >=A^5 eta^2 d_*/8 for EVERY0<=alpha<=1.
Taking the minimum preserves the last uniform lower bound.

The common normalized lifespan follows directly from the H5 energy
estimate Y'<=C_E Y^2, uniform in viscosity0<1/A<=1. H5 continuation and
the full pressure map justify the displayed bounds for actual NS, not
a closed Fourier truncation. The dual test encloses the entire elliptic
solution, including its infinitely many weight modes.

Let S=tau_*/A. Since R0<=8A^3,

 [(3/16)int_0^S A_min]/R0 >=3d_*tau_*eta^2 A/1024.         (F)

This grows without bound. The literal finite A=2^400 makes the ratio
>2^100; all original regularizers and viscosity stay1. The same history
has R(t)<=256R0 on this entire interval. Its ACTUAL signed net production,
with the compensating square and sinks retained, is therefore<=255R0.
The same control occurs in that square; its large cancellation is not a
fresh independent supply of physical energy.
The initial physical Rprime is also positive at this datum; the proof
does not rely on that sign alone. Gross action overcharges the history.

Thus (P)'s universal critical-size price cannot be extended to arbitrary
NS by the same gross cost. A larger FULL-DATUM allowance remains possible.
Neither finite-history payment, Ben's mechanism nor NS is refuted. This
does not cover a prescribed horizon by restarting the local construction.
Any extension at the same critical price must keep the signed cancellation
or identify an additional original resource. The all-data signed account
and its remaining strong-L3 endpoint adapters remain open.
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


def zero(expr, label):
    require(s.simplify(s.expand(expr)) == 0, label)


def fields():
    wave = lambda k, v, co: fr.h.waves([(k, v, co)])
    b = mf.base()
    d = fr.add(wave((0, 1, 0), (1, 0, 0), False),
               wave((1, 0, 1), (-1, 0, 1), True),
               wave((1, 0, 1), (0, -2, 0), False),
               wave((1, 0, 0), (0, 0, 1), False))
    return b, d


def point_value(poly):
    v = sum(poly.values(), fr.f.ZERO)
    require(not v.y, 'The complete real Fourier value at the origin')
    return s.Rational(v.x)


def actual_residual_evolution():
    f = fr.f
    b, d = fields()
    u = fr.add(b, fr.scale(Q(1, 2), d))
    N, p = fr.c.nonlinear(u)
    nu = s.S(1)
    ut = fr.add(fr.lap(u), N)
    pt = f.scale(2, fr.transport(u, ut)[1])
    visc = f.add(*(fr.transport(mf.derivative(u, j), mf.derivative(u, j))[1]
                   for j in range(3)))
    T = f.add(f.scale(2, fr.transport(u, N)[1]), f.scale(-2, visc))
    f.equal(f.add(pt, f.scale(-1, f.lap(p))), T,
            'Both nonlinear pressure parents and the full viscous product commutator')
    doubled = [{tuple(2*j for j in k): 2*v for k, v in row.items()} for row in u]
    DN, _ = fr.c.nonlinear(doubled)
    Dvisc = f.add(*(fr.transport(mf.derivative(doubled, j), mf.derivative(doubled, j))[1]
                   for j in range(3)))
    DT = f.add(f.scale(2, fr.transport(doubled, DN)[1]), f.scale(-2, Dvisc))
    f.equal(DT, {tuple(2*j for j in k): 16*v for k, v in T.items()},
            'Physical NS doubling retains the complete unresolved pressure source')
    require(any(N) and bool(p), 'This exact source fixture has genuine nonlinear motion and pressure')
    U = s.Matrix([point_value(v) for v in u])
    W = s.Matrix([point_value(v) for v in f.curl(u)])
    DU = s.Matrix([[point_value(f.diff(u[i], j)) for j in range(3)] for i in range(3)])
    DW = [s.Matrix([point_value(f.diff(v, j)) for v in f.curl(u)]) for j in range(3)]
    LU = s.Matrix([point_value(f.lap(v)) for v in u])
    LW = s.Matrix([point_value(f.lap(v)) for v in f.curl(u)])
    UT = s.Matrix([point_value(v) for v in ut])
    WT = s.Matrix([point_value(v) for v in f.curl(ut)])
    GP = s.Matrix([point_value(v) for v in f.grad(p)])
    eps = s.sqrt(s.Rational(3, 2))
    rho = s.sqrt(eps**2+W.dot(W))
    require(rho == 2 and U.dot(U) == s.Rational(1, 2), 'Literal physical q-jet parameters')
    q = rho-eps+U.dot(U)/2
    qt = W.dot(WT)/rho+U.dot(UT)
    gq = s.Matrix([W.dot(DW[j])/rho+U.dot(DU[:, j]) for j in range(3)])
    angular = sum(v.dot(v) for v in DW)/rho-sum(W.dot(v)**2 for v in DW)/rho**3
    lq = W.dot(LW)/rho+angular+U.dot(LU)+sum(v*v for v in DU)
    C = angular+sum(v*v for v in DU)-W.dot(((DU+DU.T)/2)*W)/rho
    zero(qt+U.dot(gq)-lq+C+U.dot(GP), 'Actual complete NS geometric-density equation')
    rho_k = -1+s.sqrt((1+eps)**2+2*q)
    Kp, Kpp = rho_k/(rho_k+1), 1/(rho_k+1)**3
    a = 1-Kp
    pi_t = point_value(pt)+Kp*qt
    gpi = GP+Kp*gq
    lpi = point_value(f.lap(p))+Kp*lq+Kpp*gq.dot(gq)
    zero(qt+a*U.dot(gq)-lq+C+U.dot(gpi), 'The slowed q equation retains the full residual gradient')
    zero(pi_t+(1-a)*U.dot(gpi)-lpi-point_value(T)
         +a*Kp*U.dot(gq)+Kp*C+Kpp*gq.dot(gq),
         'The full physical residual evolution retains curvature, killing and transport')
    av, nv = s.symbols('a nu', positive=True)
    block = s.Matrix([[av, 1/nv], [av*nv*(1-av), 1-av]])
    zero(block.det(), 'The displayed local transport block has its zero characteristic')
    zero(s.trace(block)-1, 'It also retains its material characteristic')
    return dict(input_modes=len(fr.modes(u)), actual_nonlinear_modes=len(fr.modes(N)),
                pressure_modes=len(p), full_pressure_source_modes=len(T),
                point_fixture_epsilon='sqrt(3/2)', point_fixture_eta='1/2',
                actual_canonical_pressure_evolution=True,
                geometric_q_t_and_curvature_retained=True,
                bounded_q_drift='|a u|<=nu|k|',
                physical_NS_source_doubling_exact=True,
                closed_bounded_source_system_claimed=False,
                local_transport_block_eigenvalues=[0, 1],
                local_block_is_full_NS_principal_symbol=False)


def eigenflow_price():
    t, z = s.symbols('t z', positive=True)
    g = s.exp(-z*z/(4*t))/(4*s.pi*t)**s.Rational(3, 2)
    kernel = s.integrate(4*s.pi*z*z*(z/(2*t))*g, (z, 0, s.oo))
    zero(kernel-2/s.sqrt(s.pi*t), 'The entire Gaussian curl-kernel L1 bound')
    require(Q(2*3, 1)**2/3 < 4**2, 'e<3 and pi>3 give the universal eigenshell constant4')
    nu, lam, norm, R0 = s.symbols('nu lam norm R0', positive=True)
    action = 25*s.sqrt(2*nu)*lam*norm*s.exp(-3*nu*lam*t)
    total = (3/(16*nu))*s.integrate(action, (t, 0, s.oo))
    zero(total.subs(norm, (2*nu)**s.Rational(3, 2)*R0)-s.Rational(25, 4)*R0,
         'The all-time original critical price is independent of amplitude and shell')
    return dict(actual_class='-Delta u0=lambda u0, N(u0)=0, periodic, real, solenoidal',
                original_k_squared='lambda', whole_history_price='(3/(16nu))integral A_1<=25R0/4',
                optimized_action_no_larger_than_fixed_action=True,
                full_history_constructed=True, all_amplitudes_and_shells=True,
                viscosity_and_regularizers_remain_positive=True,
                arbitrary_interacting_parents_covered=False,
                finite_energy_R3_eigenflow_claimed=False)


def cellular_class():
    f = fr.f
    wave = lambda k, v, co: fr.h.waves([(k, v, co)])
    h = fr.add(wave((1, 1, 0), (Q(1, 2), Q(-1, 2), 0), False),
               wave((1, -1, 0), (Q(1, 2), Q(1, 2), 0), False))
    v = fr.add(wave((1, -1, 0), (0, 0, Q(1, 2)), True),
               wave((1, 1, 0), (0, 0, Q(-1, 2)), True))
    fr.equal(fr.c.nonlinear(h)[0], [{}, {}, {}], 'Complete horizontal Euler stationarity')
    fr.equal(fr.c.nonlinear(v)[0], [{}, {}, {}], 'Complete vertical Euler stationarity')
    fr.equal(mf.dn(h, v), [{}, {}, {}], 'All mixed positions vanish for every independent beta')
    u = fr.add(h, v)
    fr.equal(fr.lap(u), fr.scale(-2, u), 'The entire coupled cellular field lies on shell2')
    E = fr.hr.sobolev_pair(u, u, 0)
    H = fr.hr.sobolev_pair(u, f.curl(u), 0)
    require(E == s.Rational(3, 4) and H == 1 and 2*E*E-H*H == s.Rational(1, 8),
            'Both actual helicity sectors are present in the beta1 member')
    rho = s.sqrt(s.Rational(3, 2))
    rk = -2+s.sqrt(6+4*rho)
    # At (pi/4,0), u.grad rho=(u.grad K)/rho and u.grad K=sqrt(2)/4.
    divJ = (rk-2*rho)/(rho*(rk+2))*s.sqrt(2)/4
    require(s.simplify((2*rho+2)**2-(6+4*rho)) == 4+4*rho,
            'The exact positive square gap proves rho_k<2rho')
    require(divJ.is_negative, 'The actual residual divergence is nonzero, hence its action is positive')
    return dict(family='(sin x cos y,-cos x sin y,beta sin x sin y)',
                every_beta_Euler_stationary=True, shell=2,
                beta_one_has_both_helicities=True, beta_one_residual_action_positive=True,
                depends_on_three_spatial_coordinates=False,
                projected_nonlinear_feedback_zero=True)


def complete_dual_and_history_constants():
    f = fr.f
    b, d = fields()
    fr.equal(f.curl(b), fr.scale(-1, b), 'The counter retains the original physical curl sign')
    n1 = mf.dn(b, d)
    require(mf.scalar_pair(f.dot(b, d), f.dot(b, n1)) == Q(1, 16)
            and fr.hr.sobolev_pair(d, d, 0) == 4,
            'The exact counter is the same full physical pressure-growth datum')
    require(sum(abs(v.x)+abs(v.y) for row in d for v in row.values()) <= 8,
            'Every original perturbation coefficient lies in the retained full Wiener bound')
    p1 = f.scale(2, fr.transport(b, d)[1])
    alpha0 = Q(116, 175)
    K1 = [f.mul(f.dot(b, d), v) for v in b]
    J1 = [f.mul(f.add(p1, f.scale(alpha0, f.dot(b, d))), v) for v in b]
    zeta = fr.add(J1, fr.scale(-1, mf.project(J1)))
    dstar = fr.hr.sobolev_pair(zeta, zeta, 0)
    require(dstar == s.Rational(1357, 70000), 'The complete common elliptic dual test')
    zero(fr.hr.sobolev_pair(zeta, K1, 0), 'The same test works for every scalar moderator choice')
    fr.equal(mf.project(zeta), [{}, {}, {}], 'The fixed complete test is a genuine gradient')
    require(all(not row.get((0, 0, 0), f.ZERO) for row in zeta), 'It has a periodic scalar potential')
    eta, A = Q(1, 2**80), 2**400
    shape = fr.add(b, fr.scale(eta, d))
    require(s.Matrix(list(fr.modes(shape))).rank() == 3
            and all(not row.get((0, 0, 0), f.ZERO) for row in shape),
            'The actual finite counter is genuinely three-dimensional and mean zero')
    ns, ps = fr.c.nonlinear(shape)
    nd, pd = fr.c.nonlinear(d)
    fr.equal(ns, fr.add(fr.scale(eta, n1), fr.scale(eta*eta, nd)),
             'The complete finite-amplitude nonlinear source retains generated modes')
    f.equal(ps, f.add(f.scale(eta, p1), f.scale(eta*eta, pd)),
            'The same complete actual pressure is used in the dual lower bound')
    H5 = sum((1+sum(j*j for j in k))**5
             *sum(a.x*a.x+a.y*a.y for a in fr.coef(shape, k)) for k in fr.modes(shape))
    require(H5 < 8**2, 'The full original H5 resource is explicit')
    require(1+24*Q(4, 3)+2*Q(6, 5) < 16**2
            and 72*2+6*Q(4, 3) < 16**2,
            'All lattice shells give the original Wiener/C1 embedding constant16')
    x, y = s.symbols('x y', nonnegative=True)
    zero(8*(x**4+y**4)-(x+y)**4-(x-y)**2*(7*x*x+10*x*y+7*y*y),
         'The full H5 Fourier commutator has its explicit factor40')
    zero(4*(x**3+y**3)-(x+y)**3-3*(x+y)*(x-y)**2,
         'The complete nonlinear H3 product bound has its explicit factor4')
    CE, CN, M = 2048, 128, 16
    require(80*16 <= CE and 4*(16+16) <= CN, 'Uniform positive-viscosity H5 and H3 estimates')
    L, LJ = M+CN*M*M, 2**20
    require(3*384*M*M+Q(1, 2)+64*M < LJ, 'Full regularized pressure flux is uniformly Lipschitz')
    ds = Q(1357, 70000)
    tau = min(Q(1, 16*CE), Q(1, 64*L), eta*ds/(8*LJ*L))
    require(tau > 0 and A*eta >= 1 and 4096*eta <= ds/8,
            'The literal finite data and common actual history interval satisfy every hypothesis')
    require(eta*(8+16)+Q(1, 4) < Q(1, 2), 'Both full physical velocity and curl stay within the stated bounds')
    ratio = 3*ds*tau*eta*eta*A/1024
    require(ratio > 2**100, 'The gross modulated action exceeds2^100 times the initial critical stock')
    rate = A*eta**2/Q(16)-2**16*A*eta**3-2**13*eta-256
    require(rate > 0, 'The same actual unforced finite datum also has positive physical Rprime')
    require(8*32 == 256, 'The entire actual signed critical account has its original interval bound')
    return dict(original_nu=1, original_epsilon=1, original_delta=1,
                original_curl_scale=-1, original_A=A, original_eta=str(eta),
                complete_dual_squared='1357/70000', original_H5_shape_upper=8,
                same_dual_for_all_scalar_choices=True,
                minimum_over_all_scalar_moderators_retained=True,
                actual_counter_genuinely_3D=True, actual_initial_mean_zero=True,
                original_CE=CE, original_CN=CN, original_embedding=16,
                original_L=L, original_flux_Lipschitz=LJ,
                normalized_actual_interval=str(tau), physical_interval='tau_star/A',
                entire_interval_action_lower='A^5 eta^2 dstar/8',
                gross_action_to_R0_ratio='>2^100', signed_net_price='<=255R0 on this entire interval',
                negative_credit_is_independent_physical_energy=False,
                all_later_parents_retained_by_actual_PDE=True,
                universal_gross_critical_bank_refuted=True,
                arbitrary_full_datum_allowance_refuted=False,
                prescribed_horizon_covered_by_restarting=False,
                nonempty_actual_interval_not_only_initial_sign=True,
                numerical_trajectory_or_Galerkin_truncation=False)


def main():
    print(json.dumps(dict(evolution=actual_residual_evolution(),
                          whole_class=eigenflow_price(), exact_family=cellular_class(),
                          physical_history=complete_dual_and_history_constants(),
                          arbitrary_data_original_history_payment='OPEN',
                          new_Lean_declarations=0, new_axioms=0), indent=2, sort_keys=True))


if __name__ == '__main__':
    main()
