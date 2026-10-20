#!/usr/bin/env python3
"""Exact fixtures for using the full physical dissipation in a history test.

The reconstruction, parabolic comparison, continuation and forced-history
arguments are analytic in README.md, not new Lean certificates. The local
sign comparison uses b=0; it is not a high-speed policy counterexample.
All physical Fourier pressure and derivative modes are retained.
"""

import json

import sympy as s

from green_history_payment import datum
from solenoidal_geometric_cost import f, pm
from zero_work_steering import at_receiver
from vorticity_direction_payment import magnitude_jet, reserve_slack, zero


def exact_density_reconstruction():
    B, C, mu, theta = s.symbols('B C mu theta', real=True)
    Lrho = -B-C-mu
    LY = -B
    LXi = -C-theta*mu
    zero(Lrho-LY-LXi+(1-theta)*mu,
         'actual density leaves only the unspent physical dissipation')
    zero((Lrho-LY-LXi).subs(theta, 1),
         'full dissipation gives an exact homogeneous remainder')
    zero(LXi.subs(theta, s.Rational(1, 2))-LXi.subs(theta, 1)-mu/2,
         'half-cost observer includes a positive causal dissipation potential')
    lag, transfer, pressure = s.symbols('lag transfer pressure', real=True)
    old_source = -lag*pressure-mu
    policy_source = -(lag-transfer)*pressure-mu
    zero(old_source-policy_source+transfer*pressure,
         'full-cost carrier changes still reconstruct through the paid corrector')
    force_vorticity, force_work = s.symbols('force_vorticity force_work', real=True)
    nu, radius = s.symbols('nu radius', positive=True)
    forcing = force_vorticity/radius+force_work/(s.sqrt(2)*nu)
    zero(Lrho+forcing-LY-LXi.subs(theta, 1)-forcing,
         'a forced fluid retains its complete density reconstruction defect')
    mean_rho_rate, mean_Xi_rate = -mu, -theta*mu
    zero(mean_Xi_rate-theta*mean_rho_rate,
         'actual geometric expenditure fixes the signed diagnostic mean')
    Z, z, rho, Y = s.symbols('Z z rho Y', real=True)
    Xi1 = rho-z-Y
    Xi_theta = Xi1+(1-theta)*Z
    zero(rho-(z+Y+Xi_theta-(1-theta)*Z),
         'comparison is an exact reconstruction, not a new fluid')
    return {
        'full_cost_equation': 'L_u Xi_1=-c.grad p/(sqrt(2)*nu)-mu_delta, Xi_1(0)=0',
        'exact_unforced_reconstruction': 'rho=T_u*rho0+Y_b+Xi_1',
        'comparison': 'Xi_theta=Xi_1+(1-theta)*Z_mu, L_u Z_mu=mu, Z_mu(0)=0',
        'diagnostic_mean': 'integral Xi_theta=theta*(R_delta(t)-R_delta(0))<=0 for theta>=0',
        'forced_reconstruction': 'rho=T_u*rho0+Y_b+Xi_1+Y_force',
        'unpaid': 'original-data price of integral||(Xi_1)_+||_infinity',
        'scope': 'PDE identities and positivity analytic; no equivalence of half-cost and full-cost prices asserted',
    }


def receiver():
    u = datum(-1)
    f.equal(pm.divergence(u), {}, 'the comparison uses the complete solenoidal datum')
    w = f.curl(u)
    B = f.jac(u)
    G = f.jac(w)
    q = f.add(*(f.mul(B[i][j], B[j][i])
                for i in range(3) for j in range(3)))
    p = f.green(q)
    f.equal(f.scale(-1, f.lap(p)), q, 'the full canonical pressure equation')
    w0 = s.Matrix([at_receiver(a) for a in w])
    B0 = s.Matrix([[at_receiver(a) for a in row] for row in B])
    G0 = s.Matrix([[at_receiver(a) for a in row] for row in G])
    production = at_receiver(f.scale(-1, f.dot(u, f.grad(p))))
    zero(w0.dot(B0*w0), 'longitudinal stretching is zero at the receiver')
    zero(production-(12*s.sqrt(11)-10*s.sqrt(2)-3*s.sqrt(22))/120,
         'all pressure source terms')
    return w0, B0, G0, production


def physical_source_tests():
    w0, B0, G0, production = receiver()
    intervals = {2: (s.Rational(1414, 1000), s.Rational(1415, 1000)),
                 11: (s.Rational(3316, 1000), s.Rational(3317, 1000)),
                 22: (s.Rational(4690, 1000), s.Rational(4691, 1000)),
                 145: (s.Rational(12041, 1000), s.Rational(12042, 1000))}
    for n, (lo, hi) in intervals.items():
        if not 0 < lo*lo < n < hi*hi:
            raise ArithmeticError(('rational radical enclosure', n))
    lower_production = (12*intervals[11][0]-10*intervals[2][1]
                        -3*intervals[22][1])/120
    if not lower_production > s.Rational(12, 125):
        raise ArithmeticError('strict pressure-production lower bound')
    a, y = s.symbols('a y', positive=True)
    # Physical r_delta=a*y/10, so y^2=1+100*delta/a^2>=1.
    wa, Ga, radius = a*w0, a*G0, a*y/10
    A = s.simplify(sum(Ga[:, j].dot(Ga[:, j])/radius
        -wa.dot(Ga[:, j])**2/radius**3 for j in range(3)))
    zero(A-a*(449*y*y-299)/(10*y**3), 'entire regularized magnitude cost')
    J = a*a*sum(b*b for b in B0)/s.sqrt(2)
    zero(J-a*a/(100*s.sqrt(2)), 'geometric cost at the same physical receiver')
    center = s.Rational(449, 330)
    remainder = s.Rational(7164451, 326700)
    zero(220*y**3-449*y*y+299
         -220*(y-center)**2*(y+center/2)-remainder,
         'uniform A_delta<=22a from a positive square and rational remainder')
    if remainder <= 0:
        raise ArithmeticError('strict rational remainder in the diffusion bound')
    lower = (20**3*s.Rational(12, 125)-s.Rational(20**2, 100))/s.sqrt(2)-22*20
    zero(lower-(382*s.sqrt(2)-440), 'full-cost source at amplitude twenty')
    if not 382*s.Rational(1414, 1000)-440 > 100:
        raise ArithmeticError('uniform all-regularizers full-cost positive margin')

    amplitude = s.Integer(12)
    delta = s.Rational(1, 100)
    actual_y = s.sqrt(1+100*delta/amplitude**2)
    cost = s.simplify((A+J).subs({a: amplitude, y: actual_y}))
    source = amplitude**3*production/s.sqrt(2)
    half, full = s.simplify(source-cost/2), s.simplify(source-cost)
    expected_half = (-144-s.Rational(216, 5)*s.sqrt(11)
        -s.Rational(793764, 105125)*s.sqrt(145)-s.Rational(9, 25)*s.sqrt(2)
        +s.Rational(432, 5)*s.sqrt(22))
    expected_full = (-144-s.Rational(216, 5)*s.sqrt(11)
        -s.Rational(1587528, 105125)*s.sqrt(145)-s.Rational(18, 25)*s.sqrt(2)
        +s.Rational(432, 5)*s.sqrt(22))
    zero(half-expected_half, 'complete half-cost source with fixed horizon regularization')
    zero(full-expected_full, 'complete full-cost source on the same datum')
    lower_half = (-144-s.Rational(216, 5)*intervals[11][1]
        -s.Rational(793764, 105125)*intervals[145][1]
        -s.Rational(9, 25)*intervals[2][1]+s.Rational(432, 5)*intervals[22][0])
    upper_full = (-144-s.Rational(216, 5)*intervals[11][0]
        -s.Rational(1587528, 105125)*intervals[145][0]
        -s.Rational(18, 25)*intervals[2][0]+s.Rational(432, 5)*intervals[22][1])
    if not lower_half > 26 or not upper_full < -64:
        raise ArithmeticError('strictly opposite physical source signs')
    return {
        'receiver': 'x=-pi/4,y=0,sin(z)=1/10,cos(z)>0',
        'actual_unforced_local_comparison': {
            'datum': '12U_-1,nu=1,delta=1/100,H=10,b=0',
            'half_cost_source': '>26', 'full_cost_source': '<-64',
            'scope': 'pointwise short-time history signs analytic; not a policy-threshold or Q0 counterexample',
        },
        'strong_forced_filter_reference': {
            'datum': '20U_-1,nu=1',
            'uniform_magnitude_cost': 'A_delta<=22a at this receiver for every delta>0',
            'full_source': '>382sqrt(2)-440>100 for every delta>0',
            'scope': 'localization and retained-memory forced concatenation analytic, not an unforced realization',
        },
    }


def sufficient_continuation_constants():
    H, nu, Omega0, M0, bank, high = s.symbols(
        'H nu Omega0 M0 bank high', positive=True)
    A0 = Omega0+M0*M0/(2*s.sqrt(2)*nu)
    K_rho = H*A0+bank+high
    zero(H*s.sqrt(H**-2)-1, 'fixed-horizon smoothing cost')
    D, G, M = s.symbols('D G M', nonnegative=True)
    young = nu*G/2+M*M*D/(2*nu)-M*s.sqrt(D*G)
    zero(young-(s.sqrt(nu*G)-M*s.sqrt(D/nu))**2/2,
         'physical enstrophy production is absorbed before Gronwall')
    zero((2*s.sqrt(2)*nu*K_rho)/nu-2*s.sqrt(2)*K_rho,
         'explicit original-data gradient-energy exponent')
    k = s.symbols('k', nonnegative=True)
    zero(2*(1+k*k)-(1+k)**2-(k-1)**2,
         'actual periodic order-one Fourier weight')
    period = s.symbols('period', positive=True)
    zero((1/period)**2*period-1/period,
         'periodic advection and time derivative have the same scale')
    zero((nu/period**2)*(period**2/period)-nu/period,
         'periodic viscosity rescaling retains the actual momentum equation')
    zero(period/period**2-1/period,
         'periodic pressure-gradient rescaling')
    lam = s.symbols('lambda', positive=True)
    zero(lam**2*lam**-2-1, 'whole-space full causal positive-peak cost is NS-critical')
    zero((H/lam**2)**-2-lam**4*H**-2,
         'prescribed horizon and regularizer rescale together')
    return {
        'open_input': 'integral_0^S||(Xi_1)_+||_infinity<=B_star(u0,nu,H) for every actual same-datum prefix',
        'K_rho': 'H*(Omega0+M0^2/(2sqrt(2)*nu))+J_b(0)+B_star',
        'BKM_bound': 'K_rho+1',
        'velocity_square_integral': '<=2sqrt(2)*nu*K_rho',
        'gradient_energy': '<=D0*exp(2sqrt(2)*K_rho)',
        'periodic_order_one_bound': '2*(E0+D0*exp(2sqrt(2)*K_rho))/(2pi)^2 after U(t,x)=u(t,2pi*x)/(2pi)',
        'periodic_pressure': 'p_new(t,x)=p(t,2pi*x)/(2pi)^2',
        'scope': 'analytic sufficient implications to existing continuation consumers; the open input is not proved',
    }


def main():
    magnitude_jet()
    reserve_slack()
    print(json.dumps({
        'exact_density_reconstruction': exact_density_reconstruction(),
        'physical_source_tests': physical_source_tests(),
        'sufficient_continuation_constants': sufficient_continuation_constants(),
        'status': 'full physical dissipation is used; arbitrary-data signed-history payment OPEN',
    }, indent=2, sort_keys=True))


if __name__ == '__main__':
    main()
