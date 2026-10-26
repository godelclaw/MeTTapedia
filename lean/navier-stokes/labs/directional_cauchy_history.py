#!/usr/bin/env python3
"""Directional Cauchy payoff, passive normalization and the unpaid tilted cost.

The analytic identities below concern actual smooth unforced NS prefixes.
The exact fixtures check their algebra and one exact viscous shear. They
do not construct the Brownian flow in Lean or bound arbitrary renewal.

For the common-noise Constantin--Iyer flow let Z=(DX omega0) composed
with X inverse. Thus E Z=omega. For an originally fixed eps>0 put
F=sqrt(1+|Z|^2/eps^2), a=Z.S.Z/(eps^2+|Z|^2), m=E F, k=E log F.
With L=dt+u.grad-nu Delta, Ito's formula gives Lm=E(aF), Lk=E a.
The random vector and its strain retain the same physical history.

Let b solve Lb=0 with b0=F0. Then 1<=b<=sqrt(1+||omega0||inf^2/eps^2).
The active log gain eta=log(m/b), initially zero, satisfies

  [dt+(u-2nu grad log b).grad-nu Delta]eta
      = E(aF)/m+nu |grad eta|^2.

Consequently ||omega||inf<=sqrt(eps^2+||omega0||inf^2) exp(sup eta).
An original-data time-integral bound for this exponential is OPEN.
The HJB sampling controls keep the physical fluid fixed; its potential
E(aF)/m depends on the full joint Cauchy history and is not closed here.

The ordinary mean component k-P^u log F0 has a finite original energy
allowance after time integration, by incompressible scalar smoothing.
That weaker payment cannot be exponentiated. At seams retain the entire
random vector, passive profile and inherited scalar histories.
"""
import json

import sympy as s

from current_spectrum_renewal import require, zero


def directed_strain():
    z = s.Matrix(s.symbols('z0:3', real=True))
    eps, nu = s.symbols('eps nu', positive=True)
    v = s.symbols('s0:6', real=True)
    strain = s.Matrix([[v[0], v[3], v[4]], [v[3], v[1], v[5]],
                       [v[4], v[5], v[2]]])
    o = s.symbols('o0:3', real=True)
    rotation = s.Matrix([[0, o[0], o[1]], [-o[0], 0, o[2]],
                         [-o[1], -o[2], 0]])
    b = strain + rotation
    r = eps**2 + z.dot(z)
    q = z*z.T/r
    a = (z.T*strain*z)[0]/r
    f = s.sqrt(r)/eps
    zdot = b*z
    zero(sum(s.diff(f, z[j])*zdot[j] for j in range(3))/f-a,
         'the exact stretching reward keeps the actual transported direction')
    zero(sum(s.diff(s.log(f), z[j])*zdot[j] for j in range(3))-a,
         'the logarithmic Cauchy reward has the same signed strain')
    zero(s.trace(q)-z.dot(z)/r, 'regularized direction trace is strictly below one')
    commutator = strain*rotation-rotation*strain
    returned = strain*b+b.T*strain-strain**2-rotation**2
    for value in returned-(strain**2-rotation**2+commutator):
        zero(value, 'the full NS strain return retains rotation and its commutator')
    qdot = (zdot*z.T+z*zdot.T)/r-2*a*q
    for i in range(3):
        for j in range(3):
            actual = sum(s.diff(q[i, j], z[l])*zdot[l] for l in range(3))
            zero(s.expand(r**2*(actual-qdot[i, j])), 'the normalized direction evolves without freezing geometry')
    tilted_tensor = f*q
    for i in range(3):
        for j in range(3):
            actual = sum(s.diff(tilted_tensor[i, j], z[l])*zdot[l] for l in range(3))
            expected = (b*tilted_tensor+tilted_tensor*b.T-a*tilted_tensor)[i, j]
            zero(s.expand(eps*s.sqrt(r)*r*(actual-expected)),
                 'the exact tilted tensor source retains its shared direction')
    # Pressure and viscosity enter the material derivative of the actual S.
    p = s.Matrix(3, 3, s.symbols('p0:9', real=True))
    lap_s = s.Matrix(3, 3, s.symbols('l0:9', real=True))
    sdot = -strain**2-rotation**2-p+nu*lap_s
    lhs = s.trace(sdot*q)+s.trace(strain*qdot)
    rhs = s.trace(q*(strain**2-rotation**2+commutator-p+nu*lap_s))-2*a*a
    zero(s.expand(r**2*(lhs-rhs)), 'pressure, diffusion and normalized-direction return have the exact coefficients')
    return dict(reward='Z^T S Z/(eps^2+|Z|^2)',
                material_stratonovich_drift='tr Q(S^2-Omega^2+[S,Omega]-Hess p+nu Delta S)-2a^2',
                material_noise='sqrt(2nu) sum_j tr(Q partial_j S) circle dW_j',
                tilted_tensor='R=E(FQ), L R=B R+R B^T-E(aFQ)',
                tilted_reward_evolution='(L-2nu grad log m.grad) bar a=tr[(R/m)(S^2-Omega^2+[S,Omega]-Hess p)]-E(a^2F)/m-(bar a)^2-(2nu/m)sum_j tr[(partial_j S)(partial_j R)]',
                rotation_and_pressure_retained=True, frozen_direction_assumed=False)


def passive_normalization():
    m, nu = s.symbols('m nu', positive=True)
    fmean, amean = s.symbols('fmean amean', real=True)
    # fmean here denotes E(aF), not a separate average of a and F.
    covariance = fmean-m*amean
    zero(fmean/m-amean-covariance/m, 'tilting preserves the joint covariance')
    gh = s.Matrix(s.symbols('h0:3', real=True))
    gb = s.Matrix(s.symbols('b0:3', real=True))
    ge = gh-gb
    zero(nu*(gh.dot(gh)-gb.dot(gb))-2*nu*gb.dot(ge)-nu*ge.dot(ge),
         'the passive Doob drift removes its own gradient cost exactly')
    c = s.Matrix(s.symbols('c0:3', real=True))
    potential = s.symbols('potential', real=True)
    ito = -potential-nu*ge.dot(ge)+c.dot(ge)
    completed = -potential+c.dot(c)/(4*nu)-(c-2*nu*ge).dot(c-2*nu*ge)/(4*nu)
    zero(ito-completed, 'physically fixed sampling HJB has the exact quadratic action and sign')
    n, lm, ln = s.symbols('n lm ln', real=True)
    gm = s.Matrix(s.symbols('m0:3', real=True))
    gn = s.Matrix(s.symbols('n0:3', real=True))
    grad_ratio = gn/m-n*gm/m**2
    quotient_law = ln/m-n*lm/m**2+2*nu*gn.dot(gm)/m**2-2*nu*n*gm.dot(gm)/m**3
    zero(quotient_law-2*nu*(gm/m).dot(grad_ratio)-(ln/m-n*lm/m**2),
         'the physically tilted reward retains its exact diffusion drift')
    return dict(passive_profile='L b=0, b0=sqrt(1+|omega0|^2/eps^2)',
                active_log_gain='eta=log(E F/b)', initial_active_gain=0,
                directed_tilt='bar a=E(aF)/E F', joint_covariance='bar a-E a=Cov(F,a)/E F',
                active_equation='[dt+(u-2nu grad log b).grad-nu Delta]eta=bar a+nu|grad eta|^2',
                BKM_majorant='sqrt(eps^2+||omega0||inf^2) integral exp(sup_x eta) dt',
                auxiliary_controls_are_fluid_forces=False,
                original_data_exponential_allowance='OPEN')


def original_mean_bank():
    h, e, nu, z, weight, remaining, constant, chi = s.symbols(
        'h e nu z weight remaining constant chi', positive=True)
    bank = s.sqrt(e*remaining/(2*nu))
    paid = 2*nu*z*s.diff(bank, e)+weight**2*s.diff(bank, remaining)-weight*s.sqrt(z)
    square = (weight*s.sqrt(e/(2*nu))-s.sqrt(remaining*z))**2/(2*bank)
    zero(paid-square, 'one nonnegative original-energy bank pays the weighted history source')
    w = constant*(chi*h+4*nu**s.Rational(-3, 4)*h**s.Rational(1, 4))
    primitive = constant**2*(chi**2*h**3/3
        +s.Rational(32, 9)*chi*nu**s.Rational(-3, 4)*h**s.Rational(9, 4)
        +s.Rational(32, 3)*nu**s.Rational(-3, 2)*h**s.Rational(3, 2))
    zero(s.diff(primitive, h)-w**2, 'complete R3 and torus smoothing weight squared integral')
    # R3 parabolic replication: E scales by lambda^-1 and H by lambda^-2.
    lam = s.symbols('lam', positive=True)
    initial_r3 = s.sqrt(e*primitive.subs(chi, 0)/(2*nu))
    zero(initial_r3.subs({e:e/lam, h:h/lam**2}, simultaneous=True)-initial_r3/lam**2,
         'the paid mean time integral has the exact R3 parabolic scaling')
    return dict(mean_component='kappa=E log F-P^u log F0',
                domains=['R3', 'periodic T3'],
                smoothing='||P^u(t,s)||2->inf<=C_D[chi_D+(nu(t-s))^(-3/4)]',
                time_weight='w_H(s)=C_D[chi_D(H-s)+4nu^(-3/4)(H-s)^(1/4)]',
                bank='sqrt(E(t) integral_t^H w_H(s)^2 ds/(2nu))',
                paid='integral_0^S ||kappa(t)||inf dt<=bank(0), every S<=H',
                all_actual_smooth_prefixes=True, every_amplitude=True,
                exponential_or_BKM_cost_paid=False, energy_component_survives_averaged_filter=True,
                old_history_or_reserve_reset_at_seams=False)


def actual_viscous_shear():
    x, y, zz, t = s.symbols('x y z t', real=True)
    amplitude, nu, eps = s.symbols('A nu eps', positive=True)
    coords = [x, y, zz]
    u = s.Matrix([amplitude*s.exp(-nu*t)*s.sin(y), 0, 0])
    du = u.jacobian(coords)
    for j in range(3):
        lap = sum(s.diff(u[j], v, 2) for v in coords)
        zero(s.diff(u[j], t)+(du*u)[j]-nu*lap,
             'exact actual unforced periodic viscous shear, pressure zero')
    zero(s.trace(du), 'actual incompressibility')
    vorticity = s.Matrix([0, 0, -s.diff(u[0], y)])
    for value in du*vorticity:
        zero(value, 'actual vorticity has no stretching anywhere')
    displacement = s.symbols('displacement', real=True)
    random_z = s.Matrix([0, 0, -amplitude*s.cos(y-displacement)])
    for value in du*random_z:
        zero(value, 'the entire correlated Cauchy vector is not stretched')
    endpoint = {y:s.pi/2}
    for value in list(vorticity)+list(du):
        zero(value.subs(endpoint), 'the endpoint has zero physical vorticity and strain at all times')
    f0 = s.sqrt(1+(amplitude/eps)**2*s.cos(y)**2)
    k0 = s.log(f0)
    heat_jet = lambda f:sum((nu*t)**j*s.diff(f, y, 2*j)/s.factorial(j) for j in range(3))
    mf = s.simplify(heat_jet(f0).subs(endpoint))
    mk = s.simplify(heat_jet(k0).subs(endpoint))
    gap = s.series(s.log(mf)-mk, t, 0, 3).removeO()
    zero(gap-amplitude**4*nu**2*t**2/eps**4,
         'raw Jensen deficit is positive passive mixing at an actual permanent vorticity zero')
    return dict(actual_NS='u=(A exp(-nu t) sin y,0,0),p=0',
                periodic_only=True, every_amplitude=True, positive_viscosity=True,
                physical_vorticity='(0,0,-A exp(-nu t) cos y)',
                actual_stretching_reward='a=0 everywhere, every realization, all time',
                raw_gap_at_y_pi_over2=str(gap)+'+O(t^3)',
                passive_solution='E F=P^u F0=b for all time',
                active_log_gain='eta=0 for all time',
                centered_mean_and_gap='kappa=Gamma=0 for all time',
                unforced_NS_blowup_or_unbounded_renewal=False)


def mean_is_not_exponential():
    t, q = s.symbols('t q', real=True)
    require(s.integrate(-2*s.log(q), (q, 0, 1)) == 2,
            'a finite ordinary mean integral does not price its exponential')
    zero(s.exp(-2*s.log(1-t))-(1-t)**-2, 'the corresponding exponential has a nonintegrable endpoint')
    return dict(example='g(t)=-2log(1-t), 0<=t<1', integral_g=2,
                integral_exp_g='infinite', actual_NS_example=False,
                arbitrary_data_cauchy_exponential_bound='OPEN')


def main():
    print(json.dumps(dict(directed_strain=directed_strain(), normalization=passive_normalization(),
        original_mean_bank=original_mean_bank(), actual_shear=actual_viscous_shear(),
        quantifier_guard=mean_is_not_exponential(),
        analytic_stochastic_and_PDE_arguments=True, new_Lean_declarations=0, new_axioms=0,
        arbitrary_data_NS_regularity='OPEN', arbitrary_data_exponential_payment='OPEN'), indent=2))


if __name__ == '__main__':
    main()
