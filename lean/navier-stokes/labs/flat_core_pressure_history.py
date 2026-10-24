#!/usr/bin/env python3
"""Actual internal pressure creates strain at an arbitrarily flat core.

Analytic local PDE arguments with exact full Fourier checks, not a new
Lean certificate or a numerical NS trajectory. No novelty is claimed.
Arbitrary-data unforced R3/T3 global regularity remains OPEN.

On the normalized 2*pi torus set f_m(s)=sin(s)^(2m+1), m>=3, and
 u0=(f_m(y), f_m(L z)/L, f_m(L x)/L), integer L>=2.
It is real, mean-zero, solenoidal and genuinely three-dimensional.
Every local velocity derivative through order2m vanishes at the origin.
The initial canonical pressure is IDENTICALLY zero: the cyclic Jacobian
has tr((Du0)^2)=0. All nonlinear output modes are nevertheless retained.

Let N=-Pi(u.grad u), and T=(partial_t-nu Delta)p, with ACTUAL pressure.
Writing F=f_m(y),G=f_m(Lz)/L,H=f_m(Lx)/L gives exactly
 T=2P(u0,N(u0))=-6(-Delta)^(-1)[F_y G_z H_x].             (S)
The full viscous pressure commutator vanishes initially. Thus p_t=T for
every nu>0, rather than an independently prescribed internal force.

Define h_m(s)=(exp(s partial_xx) f_m')(0). It is an explicit finite sum
of exp(-(2j+1)^2 s). The inverse-Laplacian heat formula gives
 (D^2 T)_yy(0)=-6 integral_0^infinity h_m'(s)h_m(L^2s)^2 ds.
The xx and zz entries equal minus half the yy entry; mixed entries are0.
The Hessian is gauge-invariant, unlike the value of p_t at one point.

This Hessian is nonzero with the desired sign for every m if L is
chosen sufficiently large, BEFORE the actual future. Indeed
 h_m(s)=c_m s^m+O(s^(m+1)), c_m=(2m+1)!/m!>0.
Rescaling s=t/L^2 and dominated convergence yield
 L^(2m)(D^2T)_yy -> -6m c_m integral_0^infinity
                                      t^(m-1)h_m(t)^2 dt <0.
The domination follows from |h_m'(s)|<=C_m s^(m-1) on s>=0;
h_m is a finite exponentially decaying sum and is not identically zero.
Hence a terminating rational search for integer L constructs the family.
This is not an asymptotic sign substituted for the finite fixtures below.
Exact checks give the strict sign at L=2 for m=1,2,3,4.

Smooth local NS existence from this finite datum supplies ACTUAL unforced
histories at every positive viscosity. For m>=3 the flat local jets imply
 Du(0,0)=D u_t(0,0)=0, D u_tt(0,0)=-D^2T(0).
All local viscous and convective contributions to this last jet vanish;
the full projected time jet independently checks it. Thus a straining
frame is generated at order t^2 by the nonlocal parent pressure response.
If gamma=-(D^2T)_yy>0, its leading strain is
 (gamma t^2/2) diag(-1/2,1,-1/2).
Changing u0 to -u0 reverses this generated strain, producing instead
two expanding axes. No external force or deleted pressure is involved.

For the literal m=3,L=2 fixture, parity keeps the material core at0.
The first three vorticity jets give
 omega(t,0)=-840nu^3(64,64,1)t^3+O(t^4).
The nonlinear terms in these jets vanish locally by the same flatness;
the pressure terms vanish after curl. Consequently the ACTUAL stretching
is gamma*722358000nu^6 t^8+O(t^9)>0 for one phase, and its leading
sign reverses for the other. Total kinetic energy still decreases.
The finite fixture below also checks the complete third vorticity jet,
retaining every term of the actual NS source, at two positive viscosities.

The two signs have the SAME entire initial geometric q field, canonical
pressure, energy and all Sobolev norms. Their local velocity jets vanish
to the same chosen order. Their pressure-history Hessians are opposite.
This refutes a closed source evolution from just q and p, or homogeneous
local estimates for this source Hessian from vanishing local jets. It
does NOT refute a nonlocal signed payment or a full-original-datum bank.
Nor does it exclude a relational summary carrying all compatible source
histories; it excludes inferring one source from these observations alone.
At m=3,L=2, translation by (pi/2,pi,pi/2) exchanges the signs; the full
histories are correspondingly translated and their integrated critical
reserves agree. Hidden orientation matters for local reconstruction,
but this example proves no growth of their difference in global stock.
No all-horizon payment, unbounded renewal, singularity or admissible
finite-energy R3 realization is claimed by this periodic construction.
"""
import json
import sympy as s
import frozen_transport_reserve as fr
import material_fine_pressure as mf

f = fr.f


def require(ok, label):
    if not bool(ok):
        raise ArithmeticError(label)


def zero(expr, label):
    require(s.simplify(expr) == 0, label)


def coefficients(m):
    return [s.Rational((-1)**j*s.binomial(2*m+1, m-j), 4**m)
            for j in range(m+1)]


def datum(m, ell):
    out = [{}, {}, {}]
    for component, coordinate, frequency in [(0, 1, 1), (1, 2, ell), (2, 0, ell)]:
        for j, coefficient in enumerate(coefficients(m)):
            k = [0, 0, 0]
            k[coordinate] = frequency*(2*j+1)
            polarization = [0, 0, 0]
            polarization[component] = coefficient/frequency
            out = fr.add(out, fr.h.waves([(tuple(k), tuple(polarization), False)]))
    return out


def scalar_model(m, ell):
    n = [(2*j+1)**2 for j in range(m+1)]
    co = [coefficients(m)[j]*(2*j+1) for j in range(m+1)]
    indices = [(a, b, c) for a in range(m+1)
               for b in range(m+1) for c in range(m+1)]
    slow = 6*sum(co[a]*co[b]*co[c]*n[a]/(n[a]+ell**2*(n[b]+n[c]))
                 for a, b, c in indices)
    fast = 6*sum(co[a]*co[b]*co[c]*ell**2*n[b]/(n[a]+ell**2*(n[b]+n[c]))
                 for a, b, c in indices)
    require(slow < 0 and fast > 0, ('literal finite Hessian signs', m, ell))
    zero(slow+2*fast, 'the generated strain source is trace-free')
    for order in range(m):
        zero(sum(co[j]*(-n[j])**order for j in range(m+1)), 'flat initial heat derivative')
    zero(sum(co[j]*(-n[j])**m for j in range(m+1))-s.factorial(2*m+1),
         'positive leading h_m Taylor coefficient')
    return dict(m=m, fast_frequency=ell, source_hessian_slow=str(slow),
                source_hessian_fast=str(fast), flat_velocity_jet_order=2*m)


def value(field):
    return s.Rational(str(f.evaluate(field)))


def hessian(field):
    return s.Matrix(3, 3, lambda i, j: value(f.diff(f.diff(field, i), j)))


def gradient_at_origin(v):
    return s.Matrix(3, 3, lambda i, j: value(f.diff(v[i], j)))


def physical_fixture():
    m, ell = 3, 2
    u = datum(m, ell)
    N, p = fr.c.nonlinear(u)
    f.equal(p, {}, 'the ENTIRE actual initial canonical pressure is zero')
    f.equal(f.add(*(f.diff(u[j], j) for j in range(3))), {}, 'physical incompressibility')
    fr.equal(N, fr.scale(-1, [f.adv(u, row) for row in u]),
             'the complete initial nonlinear source is solenoidal')
    require(any(N), 'the nonlinear source has not been suppressed')
    zero(fr.hr.sobolev_pair(u, N, 0), 'zero total nonlinear kinetic work')
    zero(fr.hr.sobolev_pair(u, u, 0)-s.Rational(1287, 4096), 'full original kinetic energy')
    zero(fr.hr.sobolev_pair(f.curl(u), f.curl(u), 0)-s.Rational(4851, 2048),
         'full original viscous dissipation resource')
    require(all(not row.get((0, 0, 0), f.ZERO) for row in u), 'real mean-zero initial datum')
    z = s.symbols('z', real=True)
    zero(s.expand_trig(sum(co*s.sin((2*j+1)*z) for j, co in enumerate(coefficients(m))))
         -s.sin(z)**(2*m+1), 'the entire odd-power Fourier profile')
    # Every component is univariate. These tests cover all its possibly
    # nonzero local derivatives; mixed derivatives vanish identically.
    for row, coordinate in zip(u, [1, 2, 0]):
        field = dict(row)
        for order in range(2*m+1):
            zero(value(field), ('all flat velocity jets', coordinate, order))
            field = f.diff(field, coordinate)
    T = f.scale(2, fr.transport(u, N)[1])
    product = f.mul(f.mul(f.diff(u[0], 1), f.diff(u[1], 2)), f.diff(u[2], 0))
    f.equal(T, f.scale(-6, f.green(product)), 'the full physical cubic pressure source')
    f.equal(f.add(*(fr.transport(mf.derivative(u, j), mf.derivative(u, j))[1]
                    for j in range(3))), {}, 'the entire viscous product commutator is zero initially')
    expected = scalar_model(m, ell)
    H = hessian(T)
    require(H == s.diag(s.Rational(expected['source_hessian_fast']),
                        s.Rational(expected['source_hessian_slow']),
                        s.Rational(expected['source_hessian_fast'])),
            'independent full Fourier Hessian and scalar inverse-Laplacian integral')
    rows = []
    for nu in [s.Integer(1), s.Rational(7, 3)]:
        jets, pressures = fr.velocity_time_jets(u, nu, 2)
        f.equal(pressures[0], p, 'same pressure in the actual evolution')
        f.equal(pressures[1], T, 'both actual pressure parents and positive viscosity')
        require(gradient_at_origin(jets[0]) == s.zeros(3)
                and gradient_at_origin(jets[1]) == s.zeros(3)
                and gradient_at_origin(jets[2]) == -H,
                'actual generated core strain from the full second NS time jet')
        omega_jets = [f.curl(v) for v in jets]
        for order in range(3):
            require(s.Matrix([value(row) for row in omega_jets[order]]) == s.zeros(3, 1),
                    ('locally vanishing actual vorticity time jet', order))
        convective_second = [f.add(f.adv(jets[2], u[i]),
                                   f.scale(2, f.adv(jets[1], jets[1][i])),
                                   f.adv(u, jets[2][i])) for i in range(3)]
        omega_third = fr.add(fr.scale(nu, fr.lap(omega_jets[2])),
                             fr.scale(-1, f.curl(convective_second)))
        expected_omega = -s.factorial(7)*nu**3*s.Matrix([64, 64, 1])
        require(s.Matrix([value(row) for row in omega_third]) == expected_omega,
                'complete actual third vorticity jet and all nonlinear parents')
        stretching_coefficient = (expected_omega/6).dot((-H/2)*(expected_omega/6))
        zero(stretching_coefficient-(-H[1, 1])*722358000*nu**6,
             'positive first stretching coefficient along the actual core history')
        rows.append(dict(nu=str(nu), actual_second_velocity_modes=len(fr.modes(jets[2])),
                         full_pressure_history_hessian_verified=True,
                         complete_third_vorticity_jet_verified=True,
                         actual_stretching_leading_order=8,
                         stretching_coefficient_over_gamma=str(722358000*nu**6)))
    minus = fr.scale(-1, u)
    Nm, pm = fr.c.nonlinear(minus)
    fr.equal(Nm, N, 'opposite phase retains every quadratic source')
    f.equal(pm, p, 'opposite phase has identical entire canonical initial pressure')
    f.equal(f.dot(minus, minus), f.dot(u, u), 'identical entire kinetic density')
    f.equal(f.dot(f.curl(minus), f.curl(minus)), f.dot(f.curl(u), f.curl(u)),
            'identical entire geometric vorticity magnitude')
    f.equal(f.scale(2, fr.transport(minus, Nm)[1]), f.scale(-1, T),
            'actual nonlocal pressure history reverses despite identical q and p')
    minus_jets, minus_pressure = fr.velocity_time_jets(minus, s.Integer(1), 2)
    f.equal(minus_pressure[1], f.scale(-1, T), 'complete opposite-phase physical pressure history')
    require(gradient_at_origin(minus_jets[2]) == H, 'actual opposite generated strain jet')
    for row in u:
        for k in row:
            require((k[0]//ell+k[1]+k[2]//ell) % 2 == 1,
                    'the stated half-period translation exchanges the two full histories')
    return dict(input_modes=len(fr.modes(u)), actual_nonlinear_modes=len(fr.modes(N)),
                initial_pressure_modes=len(p), complete_pressure_source_modes=len(T),
                same_initial_q_field=True, same_initial_pressure_field=True,
                same_initial_energy_and_Sobolev_norms=True,
                initial_energy='1287/4096', initial_enstrophy='4851/2048',
                actual_initial_energy_rate='-2nu Z0<0',
                gauge_invariant_hessian=True, local_velocity_jets_through_order=6,
                source_hessian_slow=expected['source_hessian_slow'],
                actual_strain_leading='(gamma t^2/2)diag(-1/2,1,-1/2); opposite sign reverses it',
                complete_actual_time_jets=rows, positive_viscosity_retained=True,
                actual_local_PDE_history_analytic=True, independently_prescribed_force=False,
                source_observer_is_only_a_pressure_value=False,
                pressure_hessian_regeneration_is_initial_sign_only=False,
                actual_higher_parents_omitted=False, closed_Galerkin_evolution=False,
                global_critical_stocks_differ=False,
                opposite_local_stretching_histories=True,
                same_global_stock_does_not_determine_local_strain=True,
                set_valued_compatible_history_summaries_refuted=False,
                full_datum_history_allowance_refuted=False,
                arbitrary_data_regularity='OPEN')


def main():
    rows = [scalar_model(m, 2) for m in range(1, 5)]
    print(json.dumps(dict(scalar_inverse_pressure_checks=rows, actual_NS=physical_fixture(),
                         arbitrary_flat_order_family_analytic=True,
                         uniform_original_data_signed_payment='OPEN',
                         new_Lean_declarations=0, new_axioms=0), indent=2, sort_keys=True))


if __name__ == '__main__':
    main()
