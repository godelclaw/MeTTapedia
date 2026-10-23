#!/usr/bin/env python3
"""A physical compatibility obstruction to a moment-only Bellman relaxation.

The checked periodic seed has positive critical Euler production and genuine
three-dimensional dependence. Every nonlinear output and canonical pressure
is retained. Schwartz localization, reused from critical_quadratic_barrier,
gives an odd solenoidal R3 seed U with e,m,z,l,p>0, where
 e=||U||2^2, m=||Lambda^.5 U||2^2, z=||grad U||2^2,
 l=||Lambda^1.5 U||2^2, p=2<Lambda U,N(U)>.
Odd parity gives signed helicity and its viscous derivative zero.

For u=A*lambda*U(lambda*x), E=e*A^2/lambda and M=m*A^2.
The ACTUAL unforced initial rates at this field are
 E'=-2*nu*z*A^2*lambda, M'=A^2*lambda^2*(p*A-2*nu*l).
The characteristic below matches those rates while A diverges in finite
time and E decreases to a positive limit. Reconstructing the full field
gives FORCED NS: f=u_t-nu*Delta u-N(u). Its work on E, M and helicity is
zero, but it cancels a definite newly generated Fourier packet. It is not
an unforced history, a closed Galerkin solution or an OAI forced theorem.

Consequently no finite C1 stock F(t,E,M,Hc)>=M can obey a linear Gronwall
upper inequality against ALL instantaneous NS jets with these visible
moments on every prescribed horizon. Fixed full-datum parameters do not
repair this relaxation unless they restrict it to compatible reachable
histories. This does not refute reserves with actual field compatibility,
geometric memory or a same-datum reachability restriction.

The continuum localization, controlled PDE construction and HJB comparison
are analytic arguments. These checks certify their finite Fourier algebra,
scaling and characteristic identities, not a new Lean theorem. The
arbitrary-data unforced continuation payment on R3 and T3 remains OPEN.
Related general barrier: Tao, arXiv:1402.0290, for an averaged equation;
that equation is not substituted for NS here.
"""

import json
import sympy as s

import pressure_history_source as f
import shared_plane_history as h
import closed_parent_forecast as c
import helicity_renewal as hr


def require(ok, label):
    if not ok:
        raise ArithmeticError(label)


def zero(value, label):
    require(s.simplify(s.expand(value)) == 0, (label, value))


def add(a, b):
    return [f.add(x, y) for x, y in zip(a, b)]


def scale(a, u):
    return [f.scale(a, x) for x in u]


def seed():
    return h.waves([
        ((3, 0, 0), (0, 1, 0), False),
        ((0, 4, 0), (0, 0, -1), False),
        ((3, 4, 0), (0, 0, 1), False),
        ((0, 0, 5), (1, 0, 0), False),
    ])


def actual_seed():
    u = seed()
    N, pressure = c.nonlinear(u)
    E, M = h.energy(u), hr.sobolev_pair(u, u)
    Z, L = h.enstrophy(u), hr.sobolev_pair(u, u, 3)
    production = 2*hr.sobolev_pair(u, N)
    require((E, M, Z, L, production) ==
            (2, s.Rational(17, 2), s.Rational(75, 2), s.Rational(341, 2), 2),
            'complete critical resources of the odd three-dimensional seed')
    require(s.Matrix(hr.modes(u)).rank() == 3, 'genuine three-dimensional frequency dependence')
    for row in u:
        for k, value in row.items():
            require(row.get(tuple(-a for a in k), f.ZERO) == -value,
                    'odd parity of the entire real velocity')
    f.equal(f.trace(f.jac(u)), {}, 'full input incompressibility')
    f.equal(f.trace(f.jac(N)), {}, 'every generated nonlinear output is solenoidal')
    require(len(hr.modes(N)) == 20 and len(pressure) == 4,
            'the complete pressure and all twenty nonlinear output modes remain')
    zero(h.work(u, N), 'full nonlinear energy cancellation')
    zero(h.work(u, f.curl(u)), 'zero signed helicity')
    zero(h.work(f.curl(u), N), 'full nonlinear helicity cancellation')
    zero(h.work(f.curl(u), [f.lap(a) for a in u]), 'zero viscous helicity rate')
    zero(hr.sobolev_pair(u, f.grad(pressure)), 'the full canonical pressure critical work')
    nu = s.Rational(1, 1024)
    tangent = add(N, scale(nu, [f.lap(a) for a in u]))
    zero(2*h.work(u, tangent)+2*nu*Z, 'actual positive-viscosity energy derivative')
    zero(2*hr.sobolev_pair(u, tangent)-(production-2*nu*L),
         'actual positive-viscosity critical derivative')
    require(2*hr.sobolev_pair(u, tangent) == s.Rational(1707, 1024) > 0,
            'strict initial growth is an actual full NS jet')
    minus = scale(-1, u)
    Nm, Pm = c.nonlinear(minus)
    for a, b in zip(Nm, N):
        f.equal(a, b, 'phase reversal preserves every quadratic nonlinear output')
    f.equal(Pm, pressure, 'phase reversal preserves the full pressure')
    require(h.energy(minus) == E and hr.sobolev_pair(minus, minus) == M,
            'the reversed phase has the same visible stocks')
    zero(2*hr.sobolev_pair(minus, Nm)+production, 'opposite signed critical production')

    q = (6, 4, 0)
    require(q not in hr.modes(u), 'the output carrier is absent initially')
    coefficient = hr.coefficient(N, q)
    require(coefficient == [f.ZERO, f.ZERO, f.II], 'a definite nonzero new output')
    # Independent advective computation identifies the unique contributing pair.
    parents = []
    for k in hr.modes(u):
        ell = tuple(a-b for a, b in zip(q, k))
        if ell not in hr.modes(u):
            continue
        a, b = hr.coefficient(u, k), hr.coefficient(u, ell)
        interaction = [-f.II*sum(a[j]*ell[j] for j in range(3))*bj for bj in b]
        if any(interaction):
            parents.append((k, ell, interaction))
    require(len(parents) == 1 and parents[0][0] == (3, 0, 0)
            and parents[0][1] == (3, 4, 0) and parents[0][2] == coefficient,
            'new mode is the complete unique advective contribution, not a truncation artifact')
    require(q not in pressure, 'no pressure cancellation of the new transverse output')
    return dict(E=str(E), M=str(M), Z=str(Z), L=str(L), Euler_critical_rate=str(production),
                actual_M_rate_at_nu_1_over_1024='1707/1024', energy_input='0',
                signed_helicity='0', helicity_rate='0', source_modes=20, pressure_modes=4,
                new_carrier=q, new_coefficient=['0', '0', 'i'],
                reversed_phase_Euler_critical_rate='-2', all_NS_outputs_retained=True,
                actual_unforced_jet=True, claimed_closed_mode_trajectory=False)


def characteristic():
    A, A0, ac, E, E0, e, m, z, ell, p, nu = s.symbols(
        'A A0 ac E E0 e m z ell p nu', positive=True)
    gamma = 2*m*z/(e*ell)
    lam = e*A*A/E
    Adot = e*e*p*A**5*(A-ac)/(2*m*E**2)
    EA_over_E = -gamma*ac/(A*(A-ac))
    Edot = E*EA_over_E*Adot
    ac_value = 2*nu*ell/p
    physical_Edot = -2*nu*z*A*A*lam
    physical_Mdot = A*A*lam*lam*(p*A-2*nu*ell)
    zero((Edot-physical_Edot).subs(ac, ac_value), 'characteristic pays the actual energy dissipation')
    zero((2*m*A*Adot-physical_Mdot).subs(ac, ac_value),
         'characteristic has exactly the actual critical NS rate')
    Ecurve = E0*((1-ac/A0)/(1-ac/A))**gamma
    zero(s.diff(s.log(Ecurve), A)-EA_over_E, 'integrated decreasing energy characteristic')
    zero(Ecurve.subs(A, A0)-E0, 'the original finite energy is retained at the initial state')
    # For A>=A0>ac, Einf<=E(A)<=E0 and (1-ac/A0)A<=A-ac<=A.
    dt_lower = 2*m*s.Symbol('Einf', positive=True)**2/(e*e*p*A**6)
    dt_upper = 2*m*E0**2/(e*e*p*(1-ac/A0)*A**6)
    lower = s.integrate(dt_lower, (A, A0, s.oo))
    upper = s.integrate(dt_upper, (A, A0, s.oo))
    zero(lower-2*m*s.Symbol('Einf', positive=True)**2/(5*e*e*p*A0**5),
         'strictly positive lower collapse time')
    zero(upper-2*m*E0**2/(5*e*e*p*(1-ac/A0)*A0**5),
         'finite upper collapse time of the CONTROLLED path')

    # Independent symbolic rational calibration: gamma=1 and ac=1.
    # These constants test the formula, not a separate asserted fluid field.
    cal = {e: 2, m: s.Rational(17, 2), z: 341, ell: s.Rational(5797, 2),
           p: 2, nu: s.Rational(2, 5797), A0: 2, E0: 1, ac: 1}
    curve = s.simplify(Ecurve.subs(cal))
    zero(curve-A/(2*(A-1)), 'rational characteristic calibration')
    speed = s.simplify(Adot.subs(cal).subs(E, curve))
    direct_E = s.diff(curve, A)*speed
    direct_M = s.diff(s.Rational(17, 2)*A*A, A)*speed
    direct_lam = 2*A*A/curve
    zero(direct_E+2*s.Rational(2, 5797)*341*A*A*direct_lam,
         'independent rational energy chain rule')
    zero(direct_M-A*A*direct_lam**2*(2*A-2),
         'independent rational critical chain rule')
    return dict(threshold='ac=2nu*l/p', domain='A>=A0>ac; e,m,z,l,p,nu,E0>0',
                gamma='2mz/(el)', energy='E0*((1-ac/A0)/(1-ac/A))^gamma',
                positive_terminal_energy='Einf=E0*(1-ac/A0)^gamma',
                spatial_concentration='lambda=e*A^2/E(A)',
                speed='Adot=e^2*p*A^5*(A-ac)/(2m*E(A)^2)',
                time_lower='2m*Einf^2/(5e^2*p*A0^5)',
                time_upper='2m*E0^2/(5e^2*p*(1-ac/A0)*A0^5)',
                critical_norm='M=m*A^2 -> infinity',
                all_fields_are_individually_admissible_NS_initial_data=True,
                concatenation_is_unforced=False)


def physical_force():
    A, lam, Adot, ldot, e, m, z, ell, p, nu = s.symbols(
        'A lam Adot ldot e m z ell p nu', positive=True)
    # f=(lam*Adot+A*ldot)U+A*ldot*(y.grad)U-nu*A*lam^3*DeltaU-A^2*lam^3*N(U).
    # The homogeneous identities are <U,y.grad U>=-3e/2 and
    # <Lambda U,y.grad U>=-m. Include every pressure-projected nonlinear term.
    fU, fD, fL, fN = lam*Adot+A*ldot, A*ldot, -nu*A*lam**3, -A*A*lam**3
    energy_work = 2*A/lam**2*(e*fU-s.Rational(3, 2)*e*fD-z*fL)
    critical_work = 2*A/lam*(m*fU-m*fD-ell*fL+(p/2)*fN)
    shape_Edot = 2*e*A*Adot/lam-e*A*A*ldot/lam**2
    shape_Mdot = 2*m*A*Adot
    zero(energy_work-shape_Edot-2*nu*A*A*lam*z, 'complete force energy work identity')
    zero(critical_work-shape_Mdot+A**3*lam**2*p-2*nu*A*A*lam**2*ell,
         'complete force critical work identity')
    target_Adot = A*lam**2*(A*p-2*nu*ell)/(2*m)
    target_ldot = 2*lam*target_Adot/A+2*nu*lam**3*z/e
    zero(energy_work.subs({Adot: target_Adot, ldot: target_ldot}),
         'exact force energy work is zero on the characteristic')
    zero(critical_work.subs({Adot: target_Adot, ldot: target_ldot}),
         'exact force critical work is zero on the characteristic')
    return dict(equation='u_t=nu*Delta u+N(u)+f',
                reconstructed_force='(lambda*Adot+A*lambdadot)U+A*lambdadot*(y.grad)U-nu*A*lambda^3*DeltaU-A^2*lambda^3*N(U)',
                energy_force_work='2<u,f>=0', critical_force_work='2<Lambda u,f>=0',
                helicity_force_work='2<curl u,f>=0 by odd parity',
                new_packet_force='-A^2*lambda^3*N(U) on a new packet near (6,4,0)',
                force_is_nonzero=True, full_pressure_retained=True,
                amplitude_and_spatial_scaling_are_not_actual_unforced_symmetries=True,
                internally_generated_realization_proved=False)


def force_class():
    # As A->infinity: E~constant, lambda~A^2, Adot~A^6, dt/dA~A^-6.
    # New-mode support supplies the lower bound; the entire force supplies the upper.
    power = dict(time_density=-6, force_L2=5, force_Hminus1=3,
                 energy=0, critical_moment=2, enstrophy=4)
    finite_exponent = s.Rational(4, 3)*power['force_Hminus1']+power['time_density']
    excluded_exponent = 2*power['force_Hminus1']+power['time_density']
    require(finite_exponent == -2 < -1 and excluded_exponent == 0 >= -1,
            'the force belongs only to the stated weak time class, not the stronger one')
    require(power['enstrophy']+power['time_density'] == -2 < -1,
            'finite total physical kinetic dissipation')
    return dict(asymptotic_amplitude_powers=power, finite_time_class='L^(4/3)_t dotH^(-1)_x',
                excluded_time_class='L^2_t dotH^(-1)_x',
                force_smooth_only_before_terminal_time=True,
                claimed_Clay_or_imported_forcing_hypotheses=False,
                continuum_norm_bounds='analytic, with lower bound on the newly generated packet')


def main():
    print(json.dumps(dict(
        complete_actual_seed=actual_seed(),
        moment_characteristic=characteristic(),
        reconstructed_control=physical_force(), force_scope=force_class(),
        Bellman_obstruction=dict(
            required_domain='ALL instantaneous unforced NS jets at fixed visible E,M,Hc',
            stock='C1 finite F(t,E,M,Hc)>=M; original-data parameters may be fixed',
            inequality='F_t+F_E*Eprime+F_M*Mprime+F_H*Hprime<=k(t)*F+g(t)',
            allowances='k,g fixed and integrable over the prescribed finite horizon',
            contradiction='controlled characteristic has the same visible jet rates, so Gronwall bounds F while M diverges',
            smallest_repair='retain actual generated modes and same-datum full-field history compatibility',
            refutes_unforced_regularity=False, refutes_all_original_data_reserves=False,
            actual_reachable_history_payment='OPEN', new_Lean_certification=False)),
        indent=2, sort_keys=True))


if __name__ == '__main__':
    main()
