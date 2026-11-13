#!/usr/bin/env python3
"""Mean bias and minimum-centered entropy of a thermally restricted Gaussian prior.

This is a scalar Gaussian calibration, not an SU(2) lattice counterexample.
The fine input has density proportional to exp(-beta*(u-1/sqrt(beta))**2)
on [-1/sqrt(beta),1/sqrt(beta)]. Transport uses the normalized Gaussian
kernel sqrt(beta/pi)*exp(-beta*(v-u)**2). The next conditional additionally
contains exp(-beta*v**2). All fine and output normalizers remain explicit.

In x=sqrt(beta)*u, y=sqrt(beta)*v, its output potential, up to a constant, is
 H(y)=y**2-log integral_{-1}^1 exp(-(x-1)**2-(y-x)**2) dx.
The conditional input variance is at most 1/4 by integration by parts,
including the nonnegative endpoint terms. Hence 3<=H''<=4. Nevertheless
its mean is below 1/5 and its unique mode is above 21/100, certified by
Arb when --certify is used. Thus the physical mean-mode gap exceeds
1/(100*sqrt(beta)); a generic beta-independent score-Taylor budget fails.

The source F_beta(v)=(v+2/sqrt(beta))**2/2 has a minimum-centered partition
ratio independent of beta. For 0<=t<3, its absolute logarithm is at most
log(4/(3-t))/2 by the one-dimensional quadratic sandwich. This shows why
failure of the stronger mean-bias shortcut does not refute that entropy
comparison. The analytic sandwich is not a Lean theorem here. A separate
width/force scan tests whether the fine conditional center has a growing
boundary margin; the critical family h=3*r/2 retains a nonzero limiting
thermal bias.

Requires numpy/scipy, and python-flint for --certify. Quad errors are
numerical estimates. Arb enclosures are external certificates, not Lean
proofs or premises of the Yang--Mills formalization.
"""
import argparse
import hashlib
import json
import math
import platform
from pathlib import Path

import numpy as np
import scipy
from scipy.integrate import quad
from scipy.optimize import brentq


def integrate(f, lo, hi, tol):
    return quad(f, lo, hi, epsabs=tol, epsrel=tol, limit=200)


def interval_moments(center, precision, radius, tol):
    """Stable quadratic moments, scaled at the constrained density maximum."""
    anchor = min(radius, max(-radius, center))
    f = lambda x: math.exp(-precision*((x-center)**2-(anchor-center)**2))
    z, e0 = integrate(f, -radius, radius, tol)
    m, e1 = integrate(lambda x: x*f(x), -radius, radius, tol)
    mean = m/z
    variance, e2 = integrate(lambda x: (x-mean)**2*f(x), -radius, radius, tol)
    return dict(log_partition=math.log(z)-precision*(anchor-center)**2,
                mean=mean, variance=variance/z,
                quad_error=max(e0, e1, e2)/z)


def fine_moments(y, tol=1e-12, h=1., radius=1.):
    q = interval_moments((h+y)/2, 2., radius, tol)
    log_partition = q['log_partition']-(h-y)**2/2
    return dict(partition=math.exp(log_partition), log_partition=log_partition,
                mean=q['mean'], variance=q['variance'],
                quad_error=math.exp(log_partition)*q['quad_error'])


def potential(y, t=0., source_center=2., tol=1e-12):
    return y*y-fine_moments(y, tol)['log_partition']-t*(y+source_center)**2/2


def score(y, t=0., source_center=2., tol=1e-12, h=1., radius=1.):
    return (4-t)*y-2*fine_moments(y, tol, h, radius)['mean']-t*source_center


def mode(t=0., source_center=2., tol=1e-12, h=1., radius=1.):
    bracket = 2+(2*radius+abs(t*source_center))/(4-t)
    return brentq(lambda y: score(y, t, source_center, tol, h, radius),
                  -bracket, bracket, xtol=5e-15)


def output_weight(y, t=0., source_center=2., tol=1e-12):
    return math.exp(-(1-t/2)*y*y+t*source_center*y+t*source_center**2/2
                    +fine_moments(y, tol)['log_partition'])


def staged_partition(t, source_center, tol):
    """Integrate the output Gaussian exactly, then the restricted fine input."""
    a = 2-t/2
    f = lambda x: math.sqrt(math.pi/a)*math.exp(
        -(x-1)**2-x*x+(2*x+t*source_center)**2/(4*a)+t*source_center**2/2)
    return integrate(f, -1, 1, tol)


def calculation(tol):
    # First integrate y conditional on x: E[y|x]=x/2.
    f = lambda x: math.exp(-1.5*x*x+2*x)
    z, ez = integrate(f, -1, 1, tol)
    numerator, en = integrate(lambda x: x*f(x), -1, 1, tol)
    mean = numerator/(2*z)
    minimum = mode(tol=tol)
    fm = fine_moments(minimum, tol)
    zfine, efine = integrate(lambda x: math.exp(-(x-1)**2), -1, 1, tol)
    # Integral over the intermediate output, before the next conditional.
    ztransport, etransport = integrate(lambda y: fine_moments(y, tol)['partition']/math.sqrt(math.pi),
                                     -10, 10, tol)
    z0, e0 = staged_partition(0., 2., tol)
    means = []
    for beta in [100., 1000., 10000.]:
        radius = .1*math.sqrt(beta)
        w = lambda y: output_weight(y, tol=tol)
        zc, ec = integrate(w, -radius, radius, tol)
        nc, enc = integrate(lambda y: y*w(y), -radius, radius, tol)
        means.append(dict(beta=beta, physical_chart_radius=.1,
                          scaled_radius=radius, scaled_mean=nc/zc,
                          physical_bias=(nc/zc-minimum)/math.sqrt(beta),
                          beta_abs_bias=math.sqrt(beta)*abs(nc/zc-minimum),
                          quad_error=max(ec, enc)))
    sources = []
    for t in [.1, .25, .5, 1.]:
        mt = mode(t, tol=tol)
        zs, es = staged_partition(t, 2., tol)
        zd, ed = integrate(lambda y: output_weight(y, t, tol=tol), -12, 12, tol)
        nested_error, _ = integrate(lambda y: math.exp(-(1-t/2)*y*y+2*t*y+2*t)*fine_moments(y, tol)['quad_error'], -12, 12, tol)
        a, linear, constant = 2-t/2, 2+2*t, 2*t-1
        tail_bound = 4*math.exp(-a*12**2+linear*12+constant)/(2*a*12-linear)
        entropy = math.log(zs/z0)+potential(mt, t, tol=tol)-potential(minimum, tol=tol)
        bound = math.log(4/(3-t))/2
        sources.append(dict(t=t, source_center=2., mode=mt,
                            shifted_minimum_entropy=entropy, analytic_absolute_bound=bound,
                            direct_staged_error=abs(zd-zs),
                            quad_error=max(es, ed), estimated_nested_quad_error=nested_error,
                            analytic_omitted_tail_upper_bound=tail_bound, numerical_window=[-12, 12]))
    return dict(tolerance=tol, scaled_mean=mean, scaled_mode=minimum,
                scaled_bias=mean-minimum, score_at_mode=score(minimum, tol=tol),
                current_hessian_at_mode=4-4*fm['variance'],
                mean_quad_error=en/(2*z)+abs(mean)*ez/z, fine_partition=zfine,
                transport_partition=ztransport,
                transport_mass_error=abs(ztransport/zfine-1),
                transport_quad_error=max(efine, etransport),
                transport_window=[-10, 10], transport_tail_upper_bound=2*math.exp(-81)/(9*math.sqrt(math.pi)),
                fixed_output_chart=means,
                source_comparisons=sources,
                full_output_scaling=[dict(beta=beta,
                    beta_abs_bias=math.sqrt(beta)*abs(mean-minimum))
                    for beta in [1e2, 1e4, 1e6, 1e8]])


def margin_scan(tol):
    rows = []
    for ratio in [1., 1.5, 2.]:
        for radius in [1., 2., 4., 8., 16.]:
            h = ratio*radius
            mean = interval_moments(2*h/3, 1.5, radius, tol)['mean']/2
            minimum = mode(tol=tol, h=h, radius=radius)
            q = fine_moments(minimum, tol, h, radius)
            rows.append(dict(radius=radius, fine_center_parameter=h,
                             center_to_radius_ratio=ratio, mean=mean, mode=minimum,
                             mean_mode_bias=mean-minimum,
                             untruncated_conditional_center_margin=radius-abs((h+minimum)/2),
                             current_hessian=4-4*q['variance'],
                             mode_score_residual=score(minimum, tol=tol, h=h, radius=radius)))
    return rows


def certify():
    from flint import acb, arb, ctx
    import flint
    previous = ctx.prec
    checks = []
    try:
        for precision in [192, 256]:
            ctx.prec = precision
            tol = arb(2)**(-precision+20)
            integral = lambda f: acb.integral(f, -1, 1, rel_tol=tol, abs_tol=tol)
            # Every integrand is entire; the analytic flag can be ignored.
            f = lambda x: (-(arb(3)/2)*x*x+2*x).exp()
            z = integral(lambda x, _: f(x))
            mean = integral(lambda x, _: x*f(x))/z/2
            y = acb(arb(21)/100)
            g = lambda x: (-(x-1)**2-(y-x)**2).exp()
            i0 = integral(lambda x, _: g(x))
            i1 = integral(lambda x, _: x*g(x))
            derivative = 4*y-2*i1/i0
            assert mean.imag == 0 and derivative.imag == 0
            assert mean.real < arb(1)/5 and derivative.real < 0
            limit_mean = -1/(6*arb.pi()).sqrt()
            eta = -arb(221)/1000
            limit_score = 3*eta+2*(-eta*eta/2).exp()/((2*arb.pi()).sqrt()*(eta/arb(2).sqrt()).erfc())
            assert limit_mean < -arb(23)/100 and limit_score < 0
            checks.append(dict(precision_bits=precision, mean_enclosure=str(mean),
                               score_at_21_over_100=str(derivative),
                               mean_below_one_fifth=True, mode_above_21_over_100=True,
                               scaled_bias_lower_bound='1/100',
                               critical_limit_mean=str(limit_mean), critical_limit_score_at_minus_221_over_1000=str(limit_score),
                               critical_limit_bias_lower_bound='9/1000'))
    finally:
        ctx.prec = previous
    return dict(status='EXTERNAL_ARB_CERTIFIED', python_flint=flint.__version__, checks=checks,
                analytic_premises=['Hessian lies between 3 and 4 by the truncated-Gaussian variance identity.',
                                   'Strict convexity makes a negative score at 21/100 imply a larger unique mode.',
                                   'Gaussian change of variables gives exact inverse-square-root coupling scaling.',
                                   'For h=3*r/2, translating x=r+xi and y=r/2+eta leaves the joint cost xi^2+(eta-xi)^2+eta^2, with -2*r<=xi<=0.',
                                   'Dominated Gaussian integration gives the half-line limiting mean and score; strict convexity converts their certified signs to the limiting bias bound.'],
                lean_certified=False)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--certify', action='store_true')
    parser.add_argument('--output', type=Path)
    args = parser.parse_args()
    runs = [calculation(tol) for tol in [1e-9, 1e-12]]
    assert abs(runs[0]['scaled_bias']-runs[1]['scaled_bias']) < 1e-10
    assert all(r['transport_mass_error'] < 1e-10 and
               abs(r['score_at_mode']) < 1e-10 for r in runs)
    assert all(s['direct_staged_error'] < 1e-10
               for r in runs for s in r['source_comparisons'])
    assert all(abs(s['shifted_minimum_entropy']) <= s['analytic_absolute_bound']
               for r in runs for s in r['source_comparisons'])
    scan = margin_scan(1e-12)
    assert all(abs(r['mode_score_residual']) < 1e-10 for r in scan)
    result = dict(scope='scalar Gaussian restricted-prior calibration; not an SU(2) counterexample',
                  python=platform.python_version(), numpy=np.__version__, scipy=scipy.__version__,
                  script_sha256=hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
                  normalized_kernel='sqrt(beta/pi)*exp(-beta*(v-u)^2)',
                  input_normalizer='beta^(-1/2)*integral_-1^1 exp(-(x-1)^2) dx',
                  runs=runs, thermal_margin_scan=scan,
                  certificate=certify() if args.certify else dict(status='NOT_REQUESTED'),
                  conclusion='The generic O(1/beta) mean-mode shortcut fails; the minimum-centered entropy bound survives.',
                  frozen_yang_mills_obstruction=False, formal_theorem_input=False)
    if args.output:
        args.output.write_text(json.dumps(result, indent=2)+'\n')
    print(json.dumps(result, indent=2))


if __name__ == '__main__':
    main()
