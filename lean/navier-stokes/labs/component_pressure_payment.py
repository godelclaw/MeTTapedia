#!/usr/bin/env python3
"""Full component pressure is paid; critical pressure still needs history.

These are analytic actual-NS estimates with exact algebraic/Fourier checks,
not new Lean PDE certificates or numerical NS trajectories. No novelty is
claimed. The arbitrary-data R3/T3 continuation payment remains OPEN.

## 1. Full pressure, without a frequency or geometry restriction

Keep R,D_S,D_g,W and the actual moving director from
moving_vorticity_frame. Fix original positive nu,eps,delta,sigma and a
fixed scalar a in H2 intersect W1,infty. On R3, a must be L2. Set
 b=-omega/sqrt(eps^2+|omega|^2), L=b.u-a, E_L=int L^2,
 P_b=-int L b.grad p, U=||u||3, A=||a||3,
 X^2=int |u||grad u|^2.
Let G=I-Pi be the gradient projection. Choose its finite L3 operator
norm C_Q,D once per domain. Self-adjointness and duality give the SAME
L3/2 bound. This is the classical Calderon--Zygmund input already used
by coarse_parent_pressure, not a new operator or a future-fluid constant.
Armstrong--Vicol's imported CKN RieszSecondAllExponentsPaper provides
the R3 all-exponent background; the periodic application is analytic.

The SAME unforced NS equation identifies the entire canonical pressure:
 grad p=-G((u.grad)u),
 ||grad p||_(3/2)<=C_Q,D U^(1/2) X.
Indeed |u||grad u|=(|u|^(1/2))(|u|^(1/2)|grad u|); Holder uses L6,L2.
Since |b|<=1, ||Lb||3<=U+A, regardless of director derivatives. Also
 D_S>=X^2/(2sqrt(2nu)), U^3<=(2nu)^(3/2)R.
For every original 0<eta<1, Young therefore gives on EVERY actual prefix

 |2sigma P_b|<=eta D_S+(32sigma^2 C_Q,D^2 nu^2/eta)R
                   +(8sigma^2 C_Q,D^2 sqrt(2nu)/eta)A^3.       (P)

A^3<=||a||infty||a||2^2 is original and finite. There is no smallness,
coherent-neighborhood, pressure-derivative or future-strain assumption.
The pressure includes every fine/fine and mixed interaction.

For a body force F, grad p=-G((u.grad)u)+G F. The component also has
b.F-u.(I-b tensor b)curl F/rho. Dropping either force contribution would
change the physical equation. Generic averaged energy cancellation alone
does not establish the unforced identities.

## 2. Signed moving-frame history, with no reset

Use the exact existing account
 -sigma E_Lprime=-2sigma P_b+B_S+B_diff+B_a.
The strain estimate (S) and the original |B_a|<=C_a from the previous
calculation, together with (P), imply for EVERY same-datum S<=H

 int_0^S B_diff <=sigma E_L(0)+(eta+theta)int_0^S D_S
                  +(C_P+C_S)int_0^S R+H(C_P,a+C_S,a+C_a).

Here C_P=32sigma^2 C_Q,D^2 nu^2/eta,
C_P,a=8sigma^2 C_Q,D^2 sqrt(2nu)A^3/eta, and C_S,C_S,a are exactly
the previous strain constants. Every coefficient is original. This
pays SIGNED diffusion/normalization history, not its positive variation.
Segments carry current E_L and the original a,sigma; interior seam values
cancel. The same fraction of D_S cannot be spent a second time elsewhere.

Keep the stronger joint identity before estimating the components:
 int_0^S[-2sigma P_b+B_S+B_diff+B_a]
   =sigma[E_L(0)-E_L(S)]<=sigma E_L(0).
It is valid for all actual histories, including interacting parents.
Thus this bounded correction has no separate unpaid replenishment bill.
It also gives NO critical gain by itself: J=R-sigma E_L+original_shift
is a bounded L2 correction of R, and the joint identity is exactly its
endpoint difference. The remaining full critical pressure is still W.

## 3. Why (P) cannot be reused as a continuation payment

The true receiver is F_q=(m-sqrt(delta))u, m=sqrt(q+delta), rather than Lb:
 W=-(3/(2nu))int F_q.grad p.
It grows quadratically at high speed. Its complete positive-regularizer
bound can be derived without a homogeneous replacement of q. Set
 h=(q+delta)^(3/4)-delta^(3/4).
Pointwise |F_q|<=sqrt(2nu)h^(4/3), int h^2<=R, and
 ||grad h||2^2=3D_g/(4nu).
Holder interpolation and the R3 Sobolev inequality give
 ||F_q||3<=S_D sqrt(3/2)R^(1/6)sqrt(D_g),
 |W|<=C_* R^(1/3)(D_g+D_S),
 C_*=(3sqrt(6)/4)C_Q,D S_D/sqrt(nu).                       (C)

On a torus of volume V, use ||h-mean(h)||6<=S_D||grad h||2 and
 mean(h)V^(1/6)<=H_0=(3/4)delta^(-1/4)V^(-5/6)Q_0.
The unweighted Q=int q decreases and
Q_0<=||grad u0||2^2/(2eps)+||u0||2^2/(2nu), an original bound. Then
 |W|<=C_*R^(1/3)(D_g+D_S)+eta D_S
                  +(9 C_Q,D^2 H_0^2/(2eta))R^(2/3).       (CT)
The last power is <=1+R. This accounts for the periodic mean without
applying a whole-space homogeneous Sobolev inequality to a periodic lift.

The coefficient C_*R^(1/3) of dissipation is NOT original or small for
arbitrary data. These absolute estimates consequently do not close the
all-amplitude history theorem. In R3, u_lambda=lambda u(lambda x,lambda^2t)
keeps the unregularized critical R unchanged, while D and W scale as
lambda^2. The full critical obstruction survives concentration; a fixed
linear component receiver is one parabolic order lower. Positive original
regularizers remain in (P),(C),(CT); this scaling observation is not a
substitute for a finite-parameter counterexample. The previous actual
positive-Rprime counterexample remains the relevant such obstruction.

The named remaining target is the already isolated signed history
W[(I-H_ell)P(g,g)], after the original-data coarse/material sectors are
paid. Its actual generated parents, phases, pressure and memory remain.
No bound on this history, unforced blowup or arbitrary-data regularity
is established here. The conditional robust-CIV result is unchanged.
"""
import json
from fractions import Fraction as Q

import sympy as s
import frozen_transport_reserve as fr
import material_fine_pressure as mf


def require(ok, label):
    if not bool(ok):
        raise ArithmeticError(label)


def zero(value, label):
    require(s.simplify(s.expand(value)) == 0, label)


def component_constants():
    # t=(2nu)^(1/4), v=sqrt(U); all variables below are nonnegative.
    t, v, a, x, sigma, c, eta = s.symbols('t v a x sigma c eta', positive=True)
    u = v**2
    b = 2*sigma*c*(u+a)*v
    y = eta*x*x/(2*t*t)+b*b*t*t/(2*eta)-b*x
    zero(y-eta/(2*t*t)*(x-b*t*t/eta)**2,
         'Weighted Young retains the exact physical dissipation coefficient')
    zero(4*(u**3+a**3)-u*(u+a)**2
         -3*(u+a)*(u-a)**2-a*(u+a)**2,
         'The cubic norm majorant has an explicit nonnegative remainder')
    nu = t**4/2
    zero(8*sigma**2*c**2*t**2*t**6/eta-32*sigma**2*c**2*nu**2/eta,
         'The coefficient of R is 32, with its exact viscosity power')
    require(Q(1, 6)+Q(1, 2) == Q(2, 3), 'Pressure-source Holder exponents')
    require(Q(1, 3)+Q(2, 3) == 1, 'The linear receiver pairs with L3/2 pressure')
    return dict(pressure_source='||grad p||3/2<=C_Q,D ||u||3^(1/2) X',
                full_component_bound='eta D_S+32sigma^2 C_Q,D^2 nu^2 R/eta'
                '+8sigma^2 C_Q,D^2 sqrt(2nu)||a||3^3/eta',
                director_derivative_assumed=False, smallness_assumed=False,
                future_norm_in_coefficients=False, full_pressure_retained=True)


def complete_pressure_checks():
    f = fr.f
    wave = lambda k, v, co: fr.h.waves([(k, v, co)])
    base = mf.base()
    c = fr.add(wave((0, 1, 0), (1, 0, 0), False),
               wave((1, 0, 1), (-1, 0, 1), True),
               wave((1, 0, 0), (0, 0, 1), False))
    observer = fr.add(f.grad(f.dot(base, c)), c)
    records = []
    for amplitude, phase in [(Q(3, 2), Q(2, 5)), (Q(5), Q(-3, 4)),
                              (Q(7, 3), Q(4, 3))]:
        u = fr.scale(amplitude, fr.add(base, fr.scale(phase, c)))
        f.equal(f.add(*(f.diff(u[j], j) for j in range(3))), {},
                'The complete actual datum is incompressible')
        adv = [f.adv(u, row) for row in u]
        proj = mf.project(adv)
        gadv = fr.add(adv, fr.scale(-1, proj))
        n, p = fr.c.nonlinear(u)
        gp = f.grad(p)
        fr.equal(gp, fr.scale(-1, gadv),
                 'The full pressure gradient is minus the gradient projection')
        fr.equal(n, fr.scale(-1, proj), 'The same actual projected nonlinear tangent')
        require(any(n) and bool(p), 'Interacting parents and canonical pressure are nonzero')
        pressure_poisson = f.add(*(f.mul(f.diff(u[j], i), f.diff(u[i], j))
                                   for i in range(3) for j in range(3)))
        f.equal(f.scale(-1, f.lap(p)), pressure_poisson,
                'Independent full pressure Poisson identity, without a frequency head')
        gobserver = fr.add(observer, fr.scale(-1, mf.project(observer)))
        zero(fr.hr.sobolev_pair(observer, gadv, 0)
             -fr.hr.sobolev_pair(gobserver, adv, 0),
             'The complete gradient projection is self-adjoint')
        # Include a force with BOTH solenoidal and gradient components.
        force = fr.add(observer, gp)
        gforce = fr.add(force, fr.scale(-1, mf.project(force)))
        forced_gp = fr.add(gp, gforce)
        forced_tangent = fr.add(n, mf.project(force))
        fr.equal(fr.add(forced_tangent, adv, forced_gp), force,
                 'The forced equation retains the gradient-force pressure defect')
        records.append(dict(amplitude=str(amplitude), phase=str(phase),
                            input_modes=len(fr.modes(u)),
                            full_nonlinear_modes=len(fr.modes(n)), pressure_modes=len(p),
                            full_pressure_and_forced_defect_checked=True))
    return records


def signed_history():
    sigma, ep, pp, bs, bd, ba = s.symbols('sigma ep pp bs bd ba', real=True)
    # ep is E_Lprime, while pp is P_b, with the signs fixed by actual NS.
    equation = -sigma*ep+2*sigma*pp-bs-bd-ba
    bd_formula = 2*sigma*pp-bs-ba-sigma*ep
    zero(equation.subs(bd, bd_formula), 'Exact component energy signs')
    zero((-2*sigma*pp+bs+bd+ba).subs(bd, bd_formula)+sigma*ep,
         'The complete correction is its endpoint energy difference')
    e0, e1, e2, e3 = s.symbols('e0 e1 e2 e3', nonnegative=True)
    zero(sigma*((e0-e1)+(e1-e2)+(e2-e3)) - sigma*(e0-e3),
         'Composition cancels interior seam stocks without a fresh reserve')
    eta, theta = Q(1, 8), Q(1, 8)
    require(eta+theta < 1, 'A simultaneous pressure/strain allocation is available')
    return dict(signed_diffusion_history='sigma E_L0+(eta+theta)integral D_S'
                '+(C_P+C_S)integral R+H(C_P,a+C_S,a+C_a)',
                joint_history='sigma[E_L(0)-E_L(S)]<=sigma E_L(0)',
                positive_variation_paid=False, seam_reset=False,
                dissipation_may_be_reused=False, bounded_correction_solves_critical_NS=False)


def critical_receiver():
    # x=sqrt(m), y=sqrt(sqrt(delta)); this makes every check polynomial.
    x, y, z = s.symbols('x y z', nonnegative=True)
    m, d = x*x, y*y
    a, q, h = m-d, m*m-d*d, x**3-y**3
    zero(h*h-a*q-m*d*(x-y)**2,
         'The regularized receiver has a nonnegative comparison remainder')
    zero(q-a*a-2*d*a, 'For m>=d, q is at least (m-d)^2')
    zero((m**3-d**3)-h*h-2*y**3*h, 'The original reserve controls the square of h')
    # Direct independent polynomial certificate for F_q<=sqrt(2nu)h^(4/3).
    poly = s.Poly(s.expand((h**8-a**6*q**3).subs(x, y+z)), y, z)
    require(all(c >= 0 for c in poly.coeffs()),
            'The full positive-regularizer receiver inequality has no negative coefficient')
    require(Q(1, 4) == Q(1, 4)/2+Q(3, 4)/6,
            'L4 interpolation keeps the correct two spatial exponents')
    require(Q(1, 4)*Q(4, 3) == Q(1, 3)
            and Q(3, 4)*Q(4, 3) == 1,
            'Receiver norm uses ||h||2^(1/3)||h||6')
    require((Q(3, 4)**2)*(Q(4, 3)) == Q(3, 4),
            'D_g=(4nu/3)||grad h||2^2')
    nu, c, sob, eta, h0, r = s.symbols('nu c sob eta h0 r', positive=True)
    raw = (3/(2*nu))*sob*s.sqrt(s.Rational(3, 2))*2*c*s.sqrt(nu)
    zero(raw/2-3*s.sqrt(6)*c*sob/(4*s.sqrt(nu)),
         'The full critical-pressure coefficient retains the viscosity factor')
    extra = 3*s.sqrt(2)*c*h0*r**s.Rational(1, 3)
    zero(extra**2/(4*eta)-9*c*c*h0*h0*r**s.Rational(2, 3)/(2*eta),
         'The periodic mean contributes only the stated original lower-order price')
    # A domain-fixed smallness condition would suffice; arbitrary R is not small.
    return dict(full_receiver_pointwise='|F_q|<=sqrt(2nu)h^(4/3)',
                h_square_integral_upper='R', h_gradient_square='3D_g/(4nu)',
                critical_coefficient='3sqrt(6) C_Q,D S_D R^(1/3)/(4sqrt(nu))',
                periodic_mean_paid_from_original_Q0=True,
                critical_coefficient_is_original_constant=False,
                arbitrary_amplitude_absorption_proved=False,
                direct_polynomial_receiver_terms=len(poly.terms()))


def main():
    print(json.dumps(dict(component=component_constants(),
                          actual_pressure=complete_pressure_checks(),
                          signed_history=signed_history(), critical=critical_receiver(),
                          new_Lean_declarations=0, new_axioms=0,
                          arbitrary_data_continuation='OPEN'), indent=2, sort_keys=True))


if __name__ == '__main__':
    main()
