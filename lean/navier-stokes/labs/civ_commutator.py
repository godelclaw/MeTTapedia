#!/usr/bin/env python3
"""Exact fixtures for CIV's transport commutator and lifted divergence.

Source: Constantin--Ignatova--Vicol, arXiv:2609.20803v2, Lemma 3.3.
These local polynomial fixtures do not construct ancient NS solutions.
The affine drifts can be localized outside the tested supports; the
unlocalized affine fields themselves are not globally bounded drifts.
"""
import argparse
import hashlib
import json
from pathlib import Path

import sympy as s


def run():
    checks = []

    def zero(expr, name):
        if s.simplify(expr) != 0:
            raise AssertionError(name)
        checks.append(name)

    z, x, a = s.symbols('z x a', real=True)
    eps = s.symbols('epsilon', positive=True)
    eta = s.Rational(15, 16) * (1-z**2)**2

    def integral(expr):
        return s.integrate(s.expand(expr), (z, -1, 1))

    zero(eta.subs(z, 1), 'compact kernel right endpoint')
    zero(eta.subs(z, -1), 'compact kernel left endpoint')
    zero(s.diff(eta,z).subs(z,1), 'C1 extension at right endpoint')
    zero(s.diff(eta,z).subs(z,-1), 'C1 extension at left endpoint')
    zero(integral(eta)-1, 'mollifier unit mass')
    zero(integral(z*eta), 'mollifier zero first moment')
    zero(integral(z*z*eta)-s.Rational(1,7), 'mollifier second moment')

    kernel = a*(z*s.diff(eta,z)+eta)
    zero(integral(kernel), 'complete transport kernel cancels constants')
    omitted = integral(a*z*s.diff(eta,z))
    zero(omitted+a, 'omitting divergence leaves the false constant error -a')
    q = (x-eps*z)**2
    commutator = integral(kernel*q)
    zero(commutator+2*a*eps**2/7, 'quadratic scalar commutator tends to zero')
    direct = a*x*s.diff(integral(eta*q),x)-integral(eta*2*a*(x-eps*z)**2)
    zero(direct-commutator, 'kernel equals smoothing-transport commutator')

    R, Z = s.symbols('R Z', positive=True)
    V, W = a*R, -2*a*Z
    zero(s.diff(V,R)+V/R+s.diff(W,Z), 'physical meridional incompressibility')
    lifted_divergence = 4*a+s.diff(W,Z)
    zero(lifted_divergence-2*V/R, 'five-dimensional lifted divergence is 2V/R')

    # A compact C1 product test checks the transport energy sign exactly.
    p = (1-z*z)**2
    mass = integral(p*p)
    moment = integral(p*z*s.diff(p,z))
    transport = (4*a-2*a)*moment*mass**4
    zero(transport+lifted_divergence*s.Rational(1,2)*mass**5,
         'transport energy retains minus one half of the lifted divergence')

    return {
        'source': 'https://arxiv.org/abs/2609.20803v2',
        'checks': checks,
        'passed': len(checks),
        'kernel': 'eta(z)=15/16 (1-z^2)^2 for |z|<=1, zero otherwise',
        'affine_drift': 'B(y)=a*y, div B=a',
        'constant_scalar': {'correct_commutator': '0',
                            'without_divergence_term': str(omitted)},
        'quadratic_scalar': {'q': 'y^2', 'commutator': str(commutator)},
        'lifted_drift': 'B(X,Z)=(a X,-2 a Z), X in R^4; div B=2a',
        'scope': 'exact local scalar and energy fixtures, not a proof of weak PDE comparison or an NS evolution',
        'source_sha256': hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
    }


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--output', type=Path)
    args = parser.parse_args()
    result = run()
    payload = json.dumps(result, indent=2) + '\n'
    if args.output:
        args.output.write_text(payload)
    print(payload, end='')
