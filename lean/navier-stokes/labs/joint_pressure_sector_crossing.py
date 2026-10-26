#!/usr/bin/env python3
"""An actual NS sector exit remains paid by the same geometric reserve.

Analytic local PDE arguments with exact full-output Fourier checks on
normalized period-2pi T3, viscosity one. These are not new Lean proofs,
numerical NS trajectories, or an arbitrary-data regularity theorem.

Reuse the original geometric law in critical_geometric_pressure.py:
 rho=sqrt(1+|curl u|^2), m=sqrt(rho+|u|^2/2), R=int(m^3-1),
 Rprime+D=W, W=(3/2)int p u.grad m,
 D>=(1/2)int m|grad u|^2>=0.
For any phase of b=(cos2z,sin2z,0), write u=A b+d and put
 D0=||d||W0, D1=sum_j||partial_jd||W0,
 D2=sum_j||partial_j curl d||W0,
 T=A(4+2D0+D1)+D2+D0D1.
W0 uses ordinary complex Fourier moduli, summed over components.
If A>D0 and 2A>D1, the existing receiver and dissipation bounds give
 |W|/(D/2) <= Phi(Pcap),
 Phi(Pcap)=12 Pcap(A+D0)T/[(A-D0)^2(2A-D1)^2].
The earlier coarse pressure observation is Pcap=4AD0+D0^2.

Retain the actual joint pressure instead. With P the canonical bilinear
pressure, p=A[P(b,d)+P(d,b)]+P(d,d), so
 ||p||W0 <= A Pi1+Pi2 <= 4AD0+D0^2,
 Pi1=||P(b,d)+P(d,b)||W0, Pi2=||P(d,d)||W0.
Replacing Pcap by either ||p||W0 or A Pi1+Pi2 gives nested, larger
certified regions. Every term uses the SAME d and shared phases. If the
new detector stays <=1, R(t)+(1/2)int_s^t D<=R(s); no reserve is reset.

The coarse region tracked by the actual projection below is NOT invariant.
Let b90=(-sin2z,cos2z,0) and Q project onto span{b,b90}. For every
mean-zero solenoidal u, B=Q u=A b_phase and d=(I-Q)u obey exactly
 B_t=-4B+Q N(d),
 d_t=Delta d+DN(B)[d]+(I-Q)N(d), N(u)=-Leray(u.grad u).
The mixed source has no coherent output: integrate its horizontal
derivatives and use that the horizontal mean of d_z is zero. Pressure
is retained through the Leray projection. Neither parent is prescribed.

Take the fixed rational shape d from full_pressure_entropy_weight.py,
 A=2^19, and the ORIGINAL family u_r=A b+r d, 3<=r<=4. All components
of d, its first derivatives and differentiated curl have pure-real or
pure-imaginary nonzero Fourier coefficients. Their initial W0 norms are
therefore EXACT rational Gaussian l1 sums. Let O0d=d, O1d=grad d,
O2d=grad curl d, Ld=DN(b)[d]. The checker gives
 D_j^+(0)>=r(A ell_j-delta_j)>0,
where ell_j is the signed original-support norm derivative of Oj Ld,
and delta_j is its exact viscous loss. The FULL nonlinear source,
including Q backreaction, has zero coefficients on that old support.
Every born-mode norm contribution is nonnegative; none is discarded as
an evolution equation. Ordinary moduli are used after phases evolve.
Also A'(0)=-4A+r^2<b,N(d)><0, with
 <b,N(d)>=-<d,Ld><0: the actual parent supplies the amplification.

The coarse detector increases with every D_j and decreases with A.
The exact bounds ell_0>D0/4 and delta_0<A D0/8 give its right logarithmic
derivative >=A/8 at every initial family member. At r=3 it is <1; at
r=4 it is >1. Strict monotonicity in r gives one algebraic boundary
r* in (3,4). Its actual local NS history immediately leaves the closed
coarse region. Local wellposedness and continuous dependence give a
nearby rational r<r* whose actual history starts STRICTLY inside and
crosses outside. The checker does not compute that trajectory or an
explicit crossing time.

At every initial r in [3,4], the split joint-pressure detector is <1/16.
Its continuity, uniform local existence for this compact original-data
family, and continuous dependence retain a common paid neighborhood
through the crossing. Thus the SAME R and spent D pay an actual coarse
sector exit. Loss of this sufficient certificate is not physical loss
of depletion. No invariance of the enlarged region or payment for all
subsequent renewals is proved.

For calibration, let E=||u||2^2, E_B=||B||2^2, E_d=||d||2^2, and
 T_B=2<B,N(d)>. Along every actual smooth prefix,
 E_B'+8E_B=T_B, E_d'+2||grad d||2^2=-T_B,
 E'=-2||grad u||2^2. Since ||grad b_phase||infinity<=2,
 |T_B|<=4 E^(3/2). For a prescribed H the nonnegative bank
 4(H-t)E(t)^(3/2) pays int_0^S|T_B|, S<=H, from 4H E0^(3/2).
This familiar fixed-mode energy bound does NOT price critical stretching
or all scales. No perpetual replenishment is involved.

The parabolic filter remains decisive: u=4v(4x,16t) has all modes in
4Z^3, so Q u=Q N(u)=0 and d=u. This is two applications of the ordinary
NS replication, not a reduction of arbitrary NS. A modified averaged
equation also retains its extra local residual in Rprime+D=W; energy
cancellation alone does not supply this physical geometric law.
Whole-space coverage and the arbitrary-data original-history payment
remain OPEN. No novelty priority is claimed.
"""
import json

import sympy as s

import full_pressure_entropy_weight as prior

f, c, fr = prior.f, prior.c, prior.fr
require, zero = c.require, c.zero


def observed_rows(v, level):
    if level == 0:
        return v
    w = v if level == 1 else f.curl(v)
    return [row for j in range(3) for row in c.derivative(w, j)]


def support_rate(v, w):
    """Ordinary-modulus derivative on the nonzero ORIGINAL support only."""
    total = s.Rational(0)
    for row, change in zip(v, w):
        for k, a in row.items():
            require(not (a.x and a.y), 'initial modulus equals the rational Gaussian l1 norm')
            denominator = abs(s.Rational(a.x)) + abs(s.Rational(a.y))
            h = change.get(k, f.ZERO)
            total += (s.Rational(a.x)*s.Rational(h.x)
                      + s.Rational(a.y)*s.Rational(h.y))/denominator
    return total


def detector(amplitude, norms, pressure_cap):
    d0, d1, d2 = norms
    require(amplitude > d0 and 2*amplitude > d1, 'positive physical receiver denominators')
    receiver = amplitude*(4+2*d0+d1)+d2+d0*d1
    return 12*pressure_cap*(amplitude+d0)*receiver/((amplitude-d0)**2*(2*amplitude-d1)**2)


def detector_derivatives():
    a, x, y, z = s.symbols('a x y z', positive=True)
    t = a*(4+2*x+y)+z+x*y
    p = 4*a*x+x*x
    phi = 12*p*(a+x)*t/((a-x)**2*(2*a-y)**2)
    zero(s.diff(phi, x)/phi-((4*a+2*x)/p+1/(a+x)+(2*a+y)/t+2/(a-x)),
         'positive logarithmic D0 partial, on a>x and 2a>y')
    zero(s.diff(phi, y)/phi-((a+x)/t+2/(2*a-y)), 'positive logarithmic D1 partial')
    zero(s.diff(phi, z)/phi-1/t, 'positive logarithmic D2 partial')
    tn = 4+2*x+y+(z+x*y)/a
    negative_a = (1/a+x/(a*a*(4+x/a))+x/(a*a*(1+x/a))
                  +(z+x*y)/(a*a*tn)+2*x/(a*a*(1-x/a))+2*y/(a*a*(2-y/a)))
    zero(s.diff(phi, a)/phi+negative_a, 'amplitude loss increases the coarse detector')
    zero((4*a+2*x)/p-1/x-1/(4*a+x), 'D0 logarithmic partial exceeds 1/D0')


def replicate(v, scale):
    return [{tuple(scale*j for j in k): scale*a for k, a in row.items()} for row in v]


def main():
    b, dx = prior.fields()
    d = fr.add(dx, fr.scale(s.Rational(1, 2), prior.rotate(dx)))
    b90 = [f.scale(-1, b[1]), b[0], {}]
    zero(c.moment(b, 0)-1, 'normalized first coherent phase')
    zero(c.moment(b90, 0)-1, 'normalized second coherent phase')
    zero(c.sobolev_pair(b, b90, 0), 'orthogonal actual coherent phases')

    def coherent(v):
        return fr.add(fr.scale(c.sobolev_pair(v, b, 0), b),
                      fr.scale(c.sobolev_pair(v, b90, 0), b90))

    ld, nd = c.tangent(b, d), c.nonlinear(d)
    fr.equal(coherent(d), [{}, {}, {}], 'original defect excludes both coherent phases')
    fr.equal(coherent(ld), [{}, {}, {}], 'mixed linear source has no coherent output')
    nd_perp = fr.add(nd, fr.scale(-1, coherent(nd)))
    amplitude = s.Integer(2)**19
    rates = []
    for level in range(3):
        original, linear = observed_rows(d, level), observed_rows(ld, level)
        born = observed_rows(nd_perp, level)
        norm = prior.norm(original)
        loss = sum(s.Integer(sum(j*j for j in k))*(abs(s.Rational(a.x))+abs(s.Rational(a.y)))
                   for row in original for k, a in row.items())
        linear_rate = support_rate(original, linear)
        require(all(not new.get(k, f.ZERO) for old, new in zip(original, born) for k in old),
                'full projected nonlinear source has no negative original-support contribution')
        require(amplitude*linear_rate-loss > 0, 'actual right norm derivative is strictly positive')
        rates.append(dict(norm=str(norm), linear_rate=str(linear_rate), viscous_loss=str(loss),
                          rate_lower_at_A0=str(amplitude*linear_rate-loss)))
    d0, d1, d2 = [s.Rational(row['norm']) for row in rates]
    require(s.Rational(rates[0]['linear_rate']) > d0/4
            and s.Rational(rates[0]['viscous_loss']) < amplitude*d0/8,
            'strict right logarithmic outward rate at least A/8')
    p1 = f.add(prior.pressure(b, d), prior.pressure(d, b))
    p2 = prior.pressure(d, d)
    pi1, pi2 = prior.norm([p1]), prior.norm([p2])
    require(pi1 <= 4*d0 and pi2 <= d0*d0, 'joint pressure bounds lie inside coarse upper bounds')

    def phi(r, joint=False):
        norms = [r*x for x in (d0, d1, d2)]
        pcap = amplitude*r*pi1+r*r*pi2 if joint else 4*amplitude*r*d0+(r*d0)**2
        return detector(amplitude, norms, pcap)

    brackets = {str(r): dict(coarse=str(phi(s.Integer(r))), joint=str(phi(s.Integer(r), True)))
                for r in (1, 2, 3, 4, 8, 16)}
    require(phi(s.Integer(3)) < 1 < phi(s.Integer(4)), 'one algebraic coarse boundary in (3,4)')
    require(phi(s.Integer(4), True) < s.Rational(1, 16), 'strict joint-payment margin around the reached crossing')
    detector_derivatives()
    transfer = c.sobolev_pair(d, ld, 0)
    feedback = c.sobolev_pair(b, nd, 0)
    require(transfer > 0 and feedback < 0, 'actual coherent parent supplies the perturbation amplification')
    zero(transfer+feedback, 'all nonlinear coherent and defect energy transfers cancel')
    for r in (s.Integer(3), s.Integer(4)):
        u = fr.add(fr.scale(amplitude, b), fr.scale(r, d))
        nonlinear, pressure = fr.c.nonlinear(u)
        tangent = fr.add(fr.lap(u), nonlinear)
        defect_tangent = fr.add(tangent, fr.scale(-1, coherent(tangent)))
        fr.equal(defect_tangent,
                 fr.add(fr.scale(r, fr.add(fr.lap(d), fr.scale(amplitude, ld))), fr.scale(r*r, nd_perp)),
                 'actual projected defect retains viscosity and all nonlinear backreaction')
        f.equal(pressure, f.add(f.scale(amplitude*r, p1), f.scale(r*r, p2)),
                'actual canonical pressure retains both shared components')
        zero(c.sobolev_pair(u, tangent, 0)+c.moment(u, 2), 'full unforced viscous energy law')
        zero(c.sobolev_pair(tangent, b, 0)+4*amplitude-r*r*feedback,
             'actual coherent Fourier component retains generated-parent feedback')
        zero(2*c.sobolev_pair(fr.scale(r, d), defect_tangent, 0)
             +2*r*r*c.moment(d, 2)-2*amplitude*r*r*transfer,
             'full transfer into the actual defect is balanced by the coherent loss')
    # Full equation replication; no low-mode deletion is used as an NS solution.
    for scale in (2, 4):
        lifted = replicate(u, scale)
        full_nonlinear = c.nonlinear(lifted)
        fr.equal(full_nonlinear, fr.scale(scale*scale, replicate(nonlinear, scale)),
                 'actual parabolic NS replication retains every nonlinear output')
        fr.equal(coherent(lifted), [{}, {}, {}], 'the encoded velocity has no recognized coherent parent')
        fr.equal(coherent(full_nonlinear), [{}, {}, {}], 'the encoded source has no recognized coherent parent')
    h, e, z, nu = s.symbols('h e z nu', positive=True)
    bank = 4*h*e**s.Rational(3, 2)
    zero(-s.diff(bank, h)-2*nu*z*s.diff(bank, e)+4*e**s.Rational(3, 2)
         +12*nu*h*s.sqrt(e)*z, 'one original nonnegative bank for fixed-mode energy transfer')
    print(json.dumps(dict(A='2^19', nu=1,
        mode_counts=dict(velocity=len(fr.modes(u)), tangent=len(fr.modes(tangent)), full_defect_source=len(fr.modes(nd))),
        norm_rates=rates, P1_upper=str(pi1), P2_upper=str(pi2), brackets=brackets,
        coherent_energy_transfer_coefficient=str(feedback),
        second_coherent_phase_feedback=str(c.sobolev_pair(b90, nd, 0)),
        perturbation_energy_transfer_coefficient=str(transfer),
        actual_sector_crossing='analytic local NS consequence, not a norm-curve or Galerkin construction',
        joint_region_covers_reached_crossing_analytic=True, actual_parent_projection_retains_all_feedback=True,
        coarse_detector_log_derivative_lower='A/8 at the boundary',
        improved_region_contains_coarse_region_analytic=True, strict_interior_actual_crossing_analytic=True,
        rational_interior_datum_and_crossing_time_computed=False,
        fixed_mode_power_bank='4(H-t) E(t)^(3/2); critical renewal not paid',
        future_coarse_sector_invariance='FALSE for the actual Q-tracked detector', refined_sector_global_invariance='OPEN',
        parabolic_embedding_retains_uncontrolled_NS=True,
        actual_pressure_overwhelms_diffusion_at_the_crossing=False,
        arbitrary_data_NS_regularity='OPEN', whole_space_extension='NOT CLAIMED',
        new_Lean_declarations=0, new_axioms=0, new_numerical_NS_histories=0), indent=2, sort_keys=True))


if __name__ == '__main__':
    main()
