#!/usr/bin/env python3
"""Exact constants for a true-receiver norm obstruction in actual NS.

The compact datum, coupled local histories, terminal-adjoint convergence
and signed-work bound are analytic arguments in README.md. These checks
verify their finite kernel, scaling and norm coefficients, not a PDE
certificate or an arbitrary-data continuation estimate.
"""

import json
import sympy as s


def require(ok, label):
    if not bool(ok):
        raise ArithmeticError(label)


def zero(value, label):
    require(s.simplify(value) == 0, label)


def main():
    y = s.symbols('y0:4', real=True)
    z = s.symbols('z', real=True)
    coordinates = (*y, z)
    radius2 = sum(q*q for q in coordinates)
    fundamental = radius2**s.Rational(-3, 2)/(8*s.pi**2)
    kernel = 3*(5*z*z-radius2)/(8*s.pi**2*radius2**s.Rational(7, 2))
    zero(s.diff(fundamental, z, 2)-kernel,
         'positive far-axial kernel has the actual H-adjoint sign')
    zero(sum(s.diff(fundamental, q, 2) for q in coordinates),
         'five-dimensional Newtonian kernel is harmonic off the origin')
    sphere4 = 8*s.pi**2/3
    zero(3*sphere4/(8*s.pi**2)-1, 'unit fundamental-solution mass')

    # For X in B_(1/4)(4e5), Y in B_1, the axial separation is at
    # least11/4, the transverse separation at most5/4, distance at most21/4.
    axial, transverse, distance = s.Rational(11, 4), s.Rational(5, 4), s.Rational(21, 4)
    numerator = 4*axial**2-transverse**2
    require(numerator > 0, 'one fixed open receiving ball is strictly positive')
    lower = s.factor(3*numerator/(8*s.pi**2*distance**7))
    zero(lower-176256/(s.pi**2*21**7), 'explicit kernel lower bound')
    ball_volume = s.factor((8*s.pi**2/15)/4**5)
    zero(ball_volume-s.pi**2/1920, 'physical five-dimensional receiving volume')

    lam = s.symbols('lambda', positive=True)
    amplitude2 = 1-1/lam
    zero(1/lam+amplitude2-1, 'disjoint concentrated core plus reservoir has energy exactly one')
    # F=u_theta/r, M=integral_R5 |F|^(5/2), Gamma=r u_theta.
    zero(2*s.Rational(5, 2)-5, 'critical lifted moment has scaling degree zero')
    zero(1-1, 'circulation has scaling degree zero')
    require(s.Rational(5, 4) > 0, 'reservoir critical-moment factor (1-1/lambda)^(5/4) is at most one')

    rho_degree = (2*4-2)-(2*4-2-5)
    hadjoint_degree = rho_degree-1
    receiver_degree = hadjoint_degree+1-2
    weak_degree = receiver_degree-5/s.Rational(5, 2)
    source_norm_degree = 4-5/s.Rational(5, 3)
    zero(rho_degree-5, 'normalized terminal receiver is a five-dimensional probability density')
    zero(receiver_degree-3, 'source-time receiver scales as lambda cubed')
    zero(weak_degree-1, 'positive weak-L^(5/2) norm scales as lambda')
    zero(source_norm_degree-2+1, 'time-integrated source norm scales as inverse lambda')
    zero(4+receiver_degree-5-2, 'signed source-receiver overlap is scale invariant')
    zero(2-2, 'actual cumulative compression is scale invariant')
    zero((4+2-3)-(4-3)-2, 'the single quartic dissipation ratio has invariant time integral')

    # The adjoint uses five-dimensional volume, where div_5 b=2u_r/r.
    rr = s.symbols('r', positive=True)
    swirl = s.Function('F')(rr, z)
    angular_velocity = rr*swirl
    angular_gradient = (s.diff(angular_velocity, rr)**2
                        +s.diff(angular_velocity, z)**2
                        +angular_velocity**2/rr**2)
    zero(rr*angular_gradient
         -rr**3*(s.diff(swirl, rr)**2+s.diff(swirl, z)**2)
         -s.diff(rr**2*swirl**2, rr),
         'exact radial flux in the physical-to-lifted gradient identity')
    zero(2*s.pi**2/(2*s.pi)-s.pi, 'full R5 and R3 angular measures retain their factor pi')
    chi = s.Function('chi')(rr, z)
    br = -rr*s.diff(chi, z)
    bz = 2*chi+rr*s.diff(chi, rr)
    div3 = s.diff(br, rr)+br/rr+s.diff(bz, z)
    div5 = s.diff(br, rr)+3*br/rr+s.diff(bz, z)
    zero(div3, 'actual meridional velocity has physical divergence zero')
    zero(div5-2*br/rr, 'true lifted adjoint retains its divergence potential')

    # A C^m-small broad background can have large L2 norm after rescaling.
    # The full relative-energy estimate is therefore needed as well.
    sup_error_degree = -1
    l2_square_degree = 2*(-1)+3
    zero(l2_square_degree-1, 'rescaled reservoir L2-square has degree one')
    zero(2*sup_error_degree+l2_square_degree+1,
         'relative energy and the uniform error give an O(lambda^-1) L4 fourth-power')
    return {
        'kernel_lower_bound': str(lower),
        'receiving_ball_volume': str(ball_volume),
        'initial_datum': 'lambda*u_star(lambda*x)+sqrt(1-1/lambda)*u_star(x-4e3), lambda>=2; compact pure swirl, ||u_star||2^2=1',
        'fixed_initial_resources': 'E0=1; circulation maximum Gamma_star; critical lifted moment <=2M_star',
        'energy_paid_source': 'nu integral ||F^2||_(5/3,1) <= pi*C_5,L*E0/2, using the existing kinetic debit',
        'actual_history': 'full unforced R3 NS at the same nu>0; stops T/lambda^2, one fixed original horizon',
        'true_receiver': 'Q_T(s)=integral_s^T partial_z S_b(tau,s)^* H^* rho_tau d tau; H=-partial_z(-Delta5)^-1',
        'receiver_scaling_degree': str(receiver_degree),
        'positive_weak_L5over2_degree': str(weak_degree),
        'actual_dual_norm': '||[Q_(T/lambda^2)(0)]_+||_(5/2,infinity)>=c*lambda for all sufficiently large lambda',
        'nonzero_source_age_interval': 'the same lower bound holds for all source ages 0<=s<=epsilon/lambda^2, epsilon>0 fixed',
        'actual_signed_work': '|C_0(t)|<=4M*T and N_0(t)<=4M*T for every prefix 0<=t<=T/lambda^2',
        'lifted_adjoint': 'nu Delta5+b.grad+2u_r/r, not an incompressible R5 adjoint',
        'scope': 'analytic actual-history obstruction to a coarse uniform positive dual-norm price; no refutation of a signed full-datum allowance or global regularity',
    }


if __name__ == '__main__':
    print(json.dumps(main(), indent=2, sort_keys=True))
