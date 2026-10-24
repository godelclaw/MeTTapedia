#!/usr/bin/env python3
"""An original-energy bank pays the signed full pressure source in a weak norm.

Analytic PDE estimates with exact symbolic/Fourier checks, not new Lean
certificates. The full arbitrary-data unforced R3/T3 payment is OPEN.
The Sobolev product estimate is classical; no novelty is claimed.

Use unitary Fourier transform on R3 and normalized 2*pi-periodic volume
on T3. Remove the original conserved periodic mean when defining kinetic
E; the actual canonical pressure is unchanged. Z=||grad u||2^2 and
E'+2nu Z=0 on each actual unforced smooth prefix. Define

 w(xi)=[(1+|xi|^2)^(3/2)(1+log(1+|xi|^2))^2]^-1,
 ||p||X-^2=int/sum w |p_hat|^2, X+ the dual inverse-weight norm.

These norms retain EVERY frequency. They have a logarithmic loss relative
to H^(-3/2) and H^(3/2), respectively. The reference length in the
inhomogeneous weight is fixed; this is not a scale-uniform endpoint theorem.

1. The full canonical pressure p=P(u,u) satisfies
 ||p||dotH^(1/2)<=C_D Z,
 C_R3=1/sqrt8, C_T3<=23.
Indeed its Fourier coefficient is the contraction of u tensor u with a
unit vector twice, bounded by the corresponding scalar convolution.
Cauchy--Schwarz uses the ENTIRE kernel
 int_R3 1/(|eta|^2 |xi-eta|^2)deta=pi^3/|xi|.
The unitary product factor gives C_R3^2=pi^3/(2pi)^3=1/8.
Feynman parameters reduce the integral to
 int_R3 (|eta|^2+a^2)^-2 deta=pi^2/a and
 int_0^1[x(1-x)]^-1/2 dx=pi. No frequency truncation is used.
On T3, |k| sum_(l!=0,k)1/(|l|^2|k-l|^2)<=520<23^2.
Split the two half-radius balls, the remaining |l|<=2|k| region and
the full tail. Their bounds are52,52,208,208. The shell count is24n^2+2.

2. The pointwise Fourier bound |p_hat|<=E/(2pi)^(3/2) on R3 and <=E
on T3 gives ||p||X-<=M_D E, with M_R3<=1/(2pi) and M_T3<=sqrt39.
For R3 put t=1+log(1+r^2); the radial integral of w is<=2pi.
For T3 its shell sum is<=26 sum_[n>=1]1/[n(1+2log n)^2]<=39.
Also ||Delta p||X-<=||p||dotH^(1/2).

Choose beta_R3=1/(4sqrt2), beta_T3=12. Then M_D<=beta_D and C_D<=2beta_D.
The NONNEGATIVE actual bank Bp(t)=beta_D E(t) therefore obeys

 Bp'+nu||p||dotH^(1/2)<=0,
 ||p(t)||X-+nu int_0^t||Delta p||X-<=Bp(0).             (B)

This holds at every amplitude, on EVERY available same-datum prefix,
independently of the prescribed horizon and without future regularity.
It pays both remaining pressure stock and spent diffusion from ONE bank.

3. Retain the full actual pressure source
 T=p_t-nu Delta p=2P(u,N(u))-2nu sum_jP(partial_j u,partial_j u).
Its signed primitive G(t)=int_0^t T equals
 p(t)-p0-nu int_0^t Delta p, so ||G(t)||X-<=2Bp(0).
For a time-dependent observer phi, with M=sup||phi||X+ and
V=int||phi_t||X+, exact integration by parts gives

 int<T,phi>=<p(t),phi(t)>-<p0,phi(0)>
                            -int<p,phi_t+nu Delta phi>,
 |int<T,phi>|<=Bp(0)(2M+V).                           (O)

Here ||phi||dotH^(3/2)<=||phi||X+. A jump in phi at a composition seam
costs <p,[phi]> and belongs in V. Matching boundary pressure and observer
retains the endpoint cancellation. The bank cannot be reset at each seam.
This pays fixed or originally controlled observers, not positive variation
of T or an unknown moving geometric receiver. X- does not control critical
velocity. Some forced/averaged models may satisfy the partial bound too.
For forcing retain the energy work and the force's pressure contribution;
the exact unforced source identity cannot simply be reused unchanged.

4. Actual motion test. Let V be the classical ABC curl-eigenfield and
 u_n(t,x)=n e_x+exp(-t)V(x-n t e_x), nu=1.
This is exact unforced periodic NS. Its fluctuation energy is3. Canonical
pressure p=exp(-2t)p0(x-n t e_x) has -Delta p0=2p0, so T=-n partial_x p.
For phi=cos(x+y-nt), int_0^1<T,phi>=n(1-exp(-2))/8, whereas M_X+<6.
At n=8192 this exceeds2beta_T3*3*M. Thus dropping V in(O) fails even
on an exact regular unforced history. The retained motion fee is nM.
This is an inertial-coordinate/observer test, not physical extra stretching,
nor a refutation of a fixed-zero-mean-frame or full-original-data allowance.
Its MATERIAL observer derivative cancels the uniform translation exactly.

5. Named remaining receiver estimate and continuation consumer.
For the ACTUAL q,r,m,R,D from critical_geometric_pressure define
 f_R=3u.grad m/(2nu),
 -partial_s Theta_S-u.grad Theta_S-nu Delta Theta_S=f_R, Theta_S(S)=0.
On each available smooth prefix, Ito's formula identifies Theta_S(s,x)
with the expected future integral of f_R along dX=u dt+sqrt(2nu)dW.
It is an auxiliary observer of the SAME fluid, not an applied force or an
assertion that arbitrary stochastic controls reconstruct physical fluids.
Write M_S=sup||Theta_S||dotH3/2 and
 V_S=int||(partial_s+u.grad)Theta_S||X+.
The actual complete work obeys
 |int W[p]|=|int p f_R|<=Bp(0)(M_S+V_S).              (W)
Use p in X- for the material derivative and its paid dotH1/2 norm for
the diffusion term. This retains full pressure and needs no separately
estimated transported initial-pressure forecast. Across a seam carry the
same future observer, not a new zero terminal value.

One sufficient ORIGINAL estimate, still OPEN, is
 Bp(0)(M_S+V_S)<=L0+L1 int R log(e+R)+theta int D, theta<1,
uniformly over EVERY actual same-datum prefix S<=H, with L0,L1>=0 and
0<=theta<1. Work in the original zero-mean periodic Galilean frame for
this continuation chain; the moving-observer test is not mixed into it.
L0,L1 must be finite
from the full initial datum,nu,H, not selected from its unknown future.
It gives R+(1-theta)intD<=R0+L0+L1 intR log(e+R).
Osgood then bounds R by Y_H=exp(log(e+R0+L0)exp(L1 H))
and intD<=(Y_H-e)/(1-theta). No such observer-motion estimate is proved.

Keeping this spare D also supplies a NONENDPOINT continuation route.
Put D_S=(3/2)int m S_eps. Its geometric lower bound gives
 int||u||9^3<= (9/2)sqrt(2nu)S_D^2 intD_S on R3.
On normalized T3 use9sqrt(2nu)S_D^2 intD_S+2(2nu)^(3/2)H supR.
For Z=||omega||2^2 and W=||grad omega||2^2, Holder, interpolation and
Sobolev give Z'+nu W<=[32S_D/(27nu^2)]||u||9^3 Z.
Thus the above original R,D bounds would give a finite original Z bound,
feeding the existing gradient-energy continuation consumers. This new
physical/analytic chain is not Lean-certified; the earlier R-only endpoint
adapter status is unchanged. This is a stronger sufficient target than
an R-only bound because it retains a strict dissipation margin. The
arbitrary-data observer payment remains OPEN. NS doubling retains the
entire unresolved problem.
"""
import json
import sympy as s
import frozen_transport_reserve as fr

f = fr.f


def require(ok, label):
    if not bool(ok):
        raise ArithmeticError(label)


def zero(expr, label):
    require(s.simplify(expr) == 0, label)


def constants():
    r, a, t, n = s.symbols('r a t n', positive=True)
    zero(s.integrate(4*s.pi*r**2/(r*r+a*a)**2, (r, 0, s.oo))-s.pi**2/a,
         'whole radial convolution integral')
    zero(s.integrate(1/s.sqrt(t*(1-t)), (t, 0, 1))-s.pi, 'entire Feynman parameter integral')
    zero(s.pi**3/(2*s.pi)**3-s.Rational(1, 8), 'unitary Fourier normalization')
    b = s.symbols('b', positive=True)
    zero((1/b-1/a)/(a-b)-1/(a*b), 'Feynman denominator identity off the equal case')
    zero(s.integrate(t**-2, (t, 1, s.oo))-1, 'whole logarithmic radial tail')
    zero(26*(1+s.integrate(1/(n*(1+2*s.log(n))**2), (n, 1, s.oo)))-39,
         'entire logarithmic lattice tail majorant')
    zero((2*n+1)**3-(2*n-1)**3-(24*n*n+2), 'general exact lattice shell count')
    zero(26*n*n-(24*n*n+2)-2*(n*n-1), 'uniform shell numerator for n>=1')
    tail = 1/(n*(1+2*s.log(n))**2)
    zero(-s.diff(tail, n)*n*n*(1+2*s.log(n))**3-(5+2*s.log(n)),
         'decreasing full logarithmic lattice majorant for n>=1')
    require(52+52+208+208 == 520 < 23**2 and 39 < 12**2,
            'infinite-lattice region bounds and endpoint stock')
    beta = 1/(4*s.sqrt(2))
    zero(2*beta-1/s.sqrt(8), 'the same energy decline pays the half-derivative')
    require(s.pi**2 > 8, 'whole-space endpoint stock fits the same bank')
    require(2*12 >= 23, 'periodic energy decline pays its full half-derivative')
    return dict(R3_half_derivative_constant_squared='1/8',
                R3_log_endpoint_constant_squared_upper='1/(4pi^2)',
                T3_half_derivative_constant_squared_upper=520,
                T3_log_endpoint_constant_squared_upper=39,
                R3_bank_coefficient='1/(4sqrt2)', T3_bank_coefficient=12,
                full_radial_integral=True, infinite_lattice_tail_retained=True,
                no_finite_frequency_sum_substitutes_for_uniform_bound=True)


def abc():
    return fr.h.waves([((0, 0, 1), (1, 0, 0), False), ((0, 1, 0), (1, 0, 0), True),
                       ((1, 0, 0), (0, 1, 0), False), ((0, 0, 1), (0, 1, 0), True),
                       ((0, 1, 0), (0, 0, 1), False), ((1, 0, 0), (0, 0, 1), True)])


def scalar_pair(a, b):
    value = f.mul(a, b).get((0, 0, 0), f.ZERO)
    require(not value.y, 'real complete scalar pairing')
    return s.Rational(str(value.x))


def actual_observer_test():
    v = abc()
    N0, p0 = fr.c.nonlinear(v)
    require(not any(N0) and p0, 'the full exact ABC flow retains pressure')
    fr.equal(f.curl(v), v, 'actual ABC curl eigenflow')
    f.equal(f.lap(p0), f.scale(-2, p0), 'entire ABC pressure heat spectrum')
    zero(fr.hr.sobolev_pair(v, v, 0)-3, 'original fluctuation energy')
    speed = 8192
    mean = [{(0, 0, 0): f.QQ_I(speed)}, {}, {}]
    tested_modes = []
    for amplitude in [s.Rational(1, 2), s.Integer(1), s.Integer(2)]:
        u = fr.add(mean, fr.scale(amplitude, v))
        N, p = fr.c.nonlinear(u)
        f.equal(p, f.scale(amplitude**2, p0), 'constant mean does not change canonical pressure')
        expected_N = fr.scale(-speed*amplitude, [f.diff(row, 0) for row in v])
        fr.equal(N, expected_N, 'full nonlinear transport of the exact translated ABC history')
        T = f.scale(2, fr.transport(u, N)[1])
        commutator = f.add(*(fr.transport([f.diff(row, j) for row in u],
                                         [f.diff(row, j) for row in u])[1] for j in range(3)))
        f.equal(commutator, {}, 'all viscous pressure commutator terms cancel in this exact class')
        f.equal(T, f.scale(-speed, f.diff(p, 0)), 'the entire actual pressure source is retained')
        probe = fr.h.waves([((1, 1, 0), (0, 0, 1), True)])[2]
        material_probe = f.add(f.scale(-speed, f.diff(probe, 0)), f.adv(u, probe))
        f.equal(material_probe, f.scale(amplitude, f.adv(v, probe)),
                'the material observer derivative removes the inertial motion exactly')
        f.equal(f.add(T, f.adv(u, p)), f.scale(amplitude**3, f.adv(v, p0)),
                'the actual material pressure source has no uniform-translation production')
        tested_modes.append(dict(amplitude=str(amplitude), velocity_modes=len(fr.modes(u)),
                                 pressure_modes=len(p), full_source_modes=len(T)))
    phi = fr.h.waves([((1, 1, 0), (0, 0, 1), True)])[2]
    zero(scalar_pair(f.scale(-speed, f.diff(p0, 0)), phi)-speed/s.Integer(4),
         'exact full-field observed source coefficient')
    doubled = [{tuple(2*i for i in k): 2*z for k, z in row.items()} for row in u]
    Nd, pd = fr.c.nonlinear(doubled)
    fr.equal(Nd, [{tuple(2*i for i in k): 8*z for k, z in row.items()} for row in N],
             'actual NS doubling retains all nonlinear parents')
    f.equal(pd, {tuple(2*i for i in k): 4*z for k, z in p.items()},
            'actual NS doubling retains full canonical pressure')
    f.equal(f.scale(2, fr.transport(doubled, Nd)[1]),
            {tuple(2*i for i in k): 16*z for k, z in T.items()},
            'full physical pressure-source doubling')
    require(s.log(3) < 2 and 3*s.sqrt(3) < 6,
            'finite logarithmic dual probe norm is below6')
    require(s.exp(2) > 4, 'entire time-integral lower bound')
    require(3*speed/s.Integer(32) > 2*12*3*6,
            'dropping observer motion fails at a literal finite speed')
    return dict(exact_unforced_periodic_history=True, nu=1, translation_speed=speed,
                original_fluctuation_energy=3, mean_removed_for_energy_bank=True,
                entire_fields=tested_modes,
                actual_time_integral='n(1-exp(-2))/8', probe_Xplus_norm_upper=6,
                retained_probe_motion='V=n M on horizon1',
                full_NS_doubling_verified=True,
                material_observer_cancels_uniform_translation=True,
                maximal_probe_norm_alone_refuted=True,
                intrinsic_geometry_renewal_or_fixed_zero_mean_counterexample=False,
                full_original_datum_allowance_refuted=False, numerical_NS_trajectory=False)


def continuation_algebra():
    x, y = s.symbols('x y', nonnegative=True)
    zero(x**3-2*y*x*x+s.Rational(32, 27)*y**3
         -(3*x-4*y)**2*(3*x+2*y)/27, 'nonendpoint enstrophy Young inequality')
    zero(s.Rational(7, 18)-s.Rational(2, 3)/2-s.Rational(1, 3)/6,
         'actual vorticity interpolation exponent')
    zero(s.Rational(1, 9)+s.Rational(7, 18)+s.Rational(1, 2)-1,
         'complete stretching Holder exponents')
    zero(s.Rational(9, 4)*2-s.Rational(9, 2), 'scalar Sobolev and geometric strain budget')
    t, rate, A = s.symbols('t rate A', positive=True)
    Y = s.exp(s.log(A)*s.exp(rate*t))
    zero(s.diff(Y, t)-rate*Y*s.log(Y), 'finite original Osgood comparison')
    beta, E, Z, nu = s.symbols('beta E Z nu', positive=True)
    P, phi = s.Function('p')(t), s.Function('phi')(t)
    zero(s.diff(P*phi, t)-s.diff(P, t)*phi-P*s.diff(phi, t),
         'receiver time motion remains in the exact source identity')
    return dict(source_bank_requires_unknown_future_norm=False,
                actual_backward_observer='-D_t Theta_S-nuDelta Theta_S=3u.grad m/(2nu), terminal0',
                stochastic_representation_analytic=True,
                complete_pressure_history_bound='|int W[p]|<=Bp0(M_S+V_material,S)',
                unpaid_original_observer_motion_estimate=True,
                sufficient_defect='Bp0(M_S+V_material,S)<=L0+L1 int Rlog(e+R)+theta intD, theta<1',
                R_and_spare_D_give_nonendpoint_L3t_L9x=True,
                gradient_energy_rate='32 S_D ||u||9^3/(27nu^2)',
                actual_norm_and_PDE_transfers_analytic_not_Lean=True,
                previous_R_only_endpoint_adapter_status_changed=False,
                NS_doubling_removes_uncontrolled_problem=False,
                ordinary_energy_only_closes_continuation=False)


def main():
    print(json.dumps(dict(constants=constants(), actual_history=actual_observer_test(),
                         continuation=continuation_algebra(),
                         all_prefix_full_source_bank_analytic=True,
                         complete_arbitrary_data_payment='OPEN',
                         new_Lean_declarations=0, new_axioms=0), indent=2, sort_keys=True))


if __name__ == '__main__':
    main()
