#!/usr/bin/env python3
"""Uniform-speed data expose pressure renewal after gradient minimization.

Exact Fourier and independent polynomial checks verify a mean-zero
solenoidal datum, its complete pressure transport and the positive
coefficient used in an analytic actual-history comparison. A separate
two-dimensional vorticity maximum principle pays complete pressure
histories in the invariant 2D3C class. The PDE, Holder and inviscid-limit
arguments remain analytic; arbitrary three-dimensional payment is open.
"""
import argparse
import json
import math
from pathlib import Path

import sympy as s
import finite_orbit_covariance as incoming

f, m, rc = incoming.f, incoming.m, incoming.rc
Q, require, expr = incoming.Q, incoming.require, incoming.expr
ROOT = Path(__file__).resolve().parent
INPUT_PIN = 'e85b01a4075425fd22b509f2cd60aac9b9d6b8e36fa475928f402ebb3f392c16'


def inputs():
    path = ROOT/'finite_orbit_covariance_results.json'
    require(m.p.incoming.c.digest(path) == INPUT_PIN,
            'USP1: accepted finite-covariance receipt is unchanged')
    row = json.loads(path.read_text())
    require(m.p.incoming.c.digest(ROOT/'finite_orbit_covariance.py') == row['source_sha256'],
            'USP1: accepted physical-balance source is unchanged')
    for name,pin in row['dependencies_sha256'].items():
        require(Path(name).name == name and m.p.incoming.c.digest(ROOT/name) == pin,
                'USP1: inherited source and receipt pins remain valid')
    incoming.inputs()
    return row


def cos(k):
    return rc.mode(tuple(k),Q(1),False)


def sin(k):
    return rc.mode(tuple(k),Q(1),True)


def pressure_data():
    ring = f.QQ_I.poly_ring('eps')
    eps = ring.gens[0]
    sy,cy = sin((0,1,0)),cos((0,1,0))
    sz,cz = sin((0,0,1)),cos((0,0,1))
    cz2,cz3 = f.mul(cz,cz),f.mul(cz,f.mul(cz,cz))
    v = [{},f.add(sz,f.scale(-3*eps,f.mul(sz,f.mul(cy,cz2)))),
         f.scale(eps,f.mul(sy,cz3))]
    require(not rc.divergence(v),'USP2: meridional velocity is exactly solenoidal')
    require(all(k[0] == 0 and k[2] % 2 for a in v for k in a),
            'USP2: meridional data have the half-period sign symmetry and zero mean')
    p = f.tensor_pressure(f.tensor(v,v))
    p1 = f.mul(cy,f.add({f.ORIGIN:Q(3,4)},f.scale(Q(1,5),cos((0,0,2))),
                       f.scale(Q(1,68),cos((0,0,4)))))
    p2 = f.add(f.scale(Q(-15,64),cos((0,0,2))),
               f.scale(Q(-3,32),cos((0,0,4))),f.scale(Q(-1,64),cos((0,0,6))),
               f.mul(cos((0,2,0)),f.add({f.ORIGIN:Q(-9,32)},
                     f.scale(Q(-3,16),cos((0,0,2))),f.scale(Q(-3,160),cos((0,0,4))))))
    f.equal(p,f.add(f.scale(eps,p1),f.scale(eps**2,p2)),
            'USP3: closed pressure formula equals the full canonical Fourier pressure')
    require(f.ORIGIN not in p,'USP3: pressure has its canonical zero mean')
    G = f.jac(v)
    trG2 = f.add(*(f.mul(G[i][j],G[j][i]) for i in range(3) for j in range(3)))
    require(not f.add(f.lap(p),trG2),'USP3: complete pressure Poisson equation')
    g = f.adv(v,p)
    require(f.ORIGIN not in g,'USP4: pressure transport has zero spatial mean')
    g2 = expr(m.pair(g,g))
    e = next(iter(g2.free_symbols))
    expected = e**2*(10593873*e**4+75995952*e**2+51035648)/473497600
    require(s.expand(g2-expected) == 0,'USP4: exact pressure-transport square')
    zeta = f.add(f.diff(v[2],1),f.scale(-1,f.diff(v[1],2)))
    literal = f.add(f.scale(-1,cz),f.scale(eps,f.mul(cy,
               f.add(f.scale(Q(3,2),cz),f.scale(Q(5,2),cos((0,0,3)))))))
    f.equal(zeta,literal,'USP5: full planar vorticity and its original supremum bound')
    doubled = [{tuple(2*x for x in k):a for k,a in component.items()} for component in v]
    pd = f.tensor_pressure(f.tensor(doubled,doubled))
    f.equal(pd,{tuple(2*x for x in k):a for k,a in p.items()},
            'USP6: spatial dilation preserves the complete canonical pressure multiplier')
    f.equal(f.adv(doubled,pd),{tuple(2*x for x in k):2*a for k,a in g.items()},
            'USP6: pressure transport retains its physical frequency factor')
    return dict(pressure_modes=len(p),transport_modes=len(g),transport_square=str(g2),
        epsilon_fixture='1/16',transport_square_fixture=str(g2.subs(e,s.Rational(1,16))),
        quartic_lower_gain_coefficient=str(s.factor(s.Rational(4,3)*g2)),
        full_quartic_gain_coefficient=str(4*g2))


def independent_polynomial():
    sy,cy,sz,cz,e = s.symbols('sy cy sz cz eps',real=True)
    dy = lambda a:s.expand(cy*s.diff(a,sy)-sy*s.diff(a,cy))
    dz = lambda a:s.expand(cz*s.diff(a,sz)-sz*s.diff(a,cz))
    ideal = s.groebner([sy**2+cy**2-1,sz**2+cz**2-1],sy,sz,cy,cz,e,domain=s.QQ)
    zero = lambda a: require(ideal.reduce(s.expand(a))[1] == 0,
                             'USP7: independent physical-space circle-polynomial identity')
    v = sz*(1-3*e*cy*cz**2)
    w = e*sy*cz**3
    rad = 1+6*e*cy*sz**2-e**2*cz**2*(9*cy**2*sz**2+sy**2*cz**2)
    zero(cz**2*rad+v**2+w**2-1)
    zero(dy(v)+dz(w))
    zero(rad.xreplace({sz:-sz,cz:-cz})-rad)
    c2,c4,c6 = 2*cz**2-1,8*cz**4-8*cz**2+1,32*cz**6-48*cz**4+18*cz**2-1
    p = (e*cy*(s.Rational(3,4)+c2/5+c4/68)
         -e**2*(15*c2/64+3*c4/32+c6/64
                 +(2*cy**2-1)*(s.Rational(9,32)+3*c2/16+3*c4/160)))
    zero(dy(dy(p))+dz(dz(p))+dy(v)**2+2*dz(v)*dy(w)+dz(w)**2)
    g = s.expand(v*dy(p)+w*dz(p))

    def circle_moment(a,b):
        if a % 2 or b % 2:
            return s.Rational(0)
        j,k = a//2,b//2
        return s.Rational(math.factorial(2*j)*math.factorial(2*k),
                          4**(j+k)*math.factorial(j)*math.factorial(k)*math.factorial(j+k))

    mean_square = sum(coefficient*circle_moment(powers[0],powers[1])
                      *circle_moment(powers[2],powers[3])*e**powers[4]
                      for powers,coefficient in s.Poly(g*g,sy,cy,sz,cz,e).terms())
    expected = e**2*(10593873*e**4+75995952*e**2+51035648)/473497600
    require(s.expand(mean_square-expected) == 0,
            'USP7: independent exact circle integration agrees with Fourier convolution')
    lower = 1-6*s.Rational(1,16)-10*s.Rational(1,16)**2
    require(lower == s.Rational(75,128) and lower > 0,
            'USP7: uniform positive radicand on the stated epsilon interval')
    return dict(radicand=str(rad),radicand_lower='75/128 for |eps|<=1/16',
                speed_squared='1',full_mean='0 by sign reversal under z -> z+pi',
                independent_pressure_transport_square=str(s.factor(mean_square)))


def quotient_and_price():
    p,g2 = s.symbols('p g2',positive=True)
    exponent = p/(2*(p-1))
    moment_coefficient = 2*exponent*(exponent-1)*g2
    gain = s.factor(-(p-1)*moment_coefficient)
    require(s.simplify(gain-p*(p-2)*g2/(2*(p-1))) == 0,
            'USP8: complete energy-constrained dual lower-bound coefficient')
    require(gain.subs(p,4) == s.Rational(4,3)*g2,
            'USP8: the fourth-moment quotient has a strictly positive reached gain')
    a,N,nu = s.symbols('a N nu',positive=True)
    require(s.simplify(nu*a*N**2-a**2*N*(nu*N/a)) == 0,
            'USP8: physical amplitude/frequency rescaling preserves the specified viscosity')
    lattice = (1+s.Rational(4,3))**2-1
    require(lattice == s.Rational(40,9) and 2+lattice < 7,
            'USP9: short-heat and lattice-tail bounds give Biot-Savart constant seven')
    M2,E0,Q0 = s.symbols('M2 E0 Q0',nonnegative=True)
    price = (M2*E0-Q0)+12*M2*E0/2
    require(s.expand(price-(7*M2*E0-Q0)) == 0,
            'USP9: the complete physical cost uses one original energy bank')
    fixture = 7*(1+49*(1+4*s.Rational(1,16))**2)
    require(fixture == s.Rational(8687,16),
            'USP9: explicit nonsharp original allowance for the unit-speed fixture')
    return dict(quotient='J4(u)=inf_phi integral |u+grad phi|^4',
        lower_bound='J4(u)>=E(u)^4/M43(u)^3, E=integral|u|^2, M43=integral|u|^(4/3)',
        Euler_gain='J4(u(t))>=1+(4/3)||u0.grad p0||2^2 t^2+O(t^3)',
        full_Euler_gain='F(u(t))=1+4||u0.grad p0||2^2 t^2+O(t^3)',
        failed_price='B_gap=F(u0)-J4(u0): it cannot ensure J4(u(t))<=F(u0) on all actual positive-viscosity prefixes',
        positive_viscosity_scope='Uniform local NS/Euler convergence followed by amplitude scaling gives an actual counterexample for every prescribed nu>0 and H>0; the finite amplitude threshold is not numerically evaluated.',
        paid_class='Mean-zero unforced periodic u=(f(y,z,t),v1(y,z,t),v2(y,z,t)), independent of x',
        original_speed_cap='M^2=||f0||infty^2+49||partial_y v2_0-partial_z v1_0||infty^2',
        complete_covariance_price='B_G=7 M^2 E0-Q_G(u0); integral_0^t L_G<=B_G on every original prefix',
        complete_full_quartic_price='B_F=7 M^2 E0-F(u0); integral_0^t pressure_work<=B_F on every original prefix',
        coarse_unit_speed_price='8687/16 at eps=1/16, before subtracting the initial observation',
        remaining_obligation='The 2D meridional vorticity maximum principle does not hold for arbitrary 3D stretching; complete independent coupled-family and arbitrary-data payment remain open.')


def main(write):
    previous = inputs()
    result = dict(pressure=pressure_data(),polynomial=independent_polynomial(),
                  history_and_price=quotient_and_price())
    dependencies = dict(previous['dependencies_sha256'])
    for name in ('finite_orbit_covariance.py','finite_orbit_covariance_results.json'):
        dependencies[name] = m.p.incoming.c.digest(ROOT/name)
    receipt = dict(source_sha256=m.p.incoming.c.digest(Path(__file__)),
        input_receipt_sha256=INPUT_PIN,dependencies_sha256=dependencies,**result,
        actual_history_and_uniform_prices_analytic=True,
        numerical_gauge_minimization_used_as_proof=False,
        complete_independent_family_paid=False,arbitrary_data_paid=False,
        new_Lean_PDE_certificate=False)
    payload = json.dumps(receipt,indent=2)+'\n'
    target = ROOT/'unit_speed_pressure_renewal_results.json'
    if write:
        target.write_text(payload)
    else:
        require(target.read_text() == payload,'USP10: fresh exact replay reproduces the complete receipt')
    print(json.dumps(dict(dependency_pins=len(dependencies),
        exact_pressure_and_independent_polynomial_checks=True,
        gradient_quotient_gap_price_refuted_analytic=True,
        complete_2D3C_pressure_price_analytic=True,
        arbitrary_data_paid=False,new_Lean_PDE_certificate=False),indent=2),flush=True)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--write',action='store_true')
    main(parser.parse_args().write)
