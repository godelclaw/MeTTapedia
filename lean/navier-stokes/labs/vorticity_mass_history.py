"""Exact fixtures for actual vorticity mass accounting and packet concentration.

The source-energy consumer has a separate Lean proof. The truncated PDE,
record-mass argument and common local existence for the coupled packet
family are analytic, as specified in the lab catalogue. These finite
checks do not construct a singular flow or certify a critical-scale gain.
"""

import json

import sympy as s


def zero(expr, label):
    if s.simplify(expr) != 0:
        raise ArithmeticError((label, expr))


def local_strain_rotation():
    x, y, z = s.symbols('x y z', real=True)
    a, q = s.symbols('a q', positive=True)
    X = [x, y, z]
    point = s.Matrix(X)
    u = s.Matrix([q*x, -q*y/2-a*z, a*y-q*z/2])
    potential = -point.cross(u)/3

    def curl(v):
        return s.Matrix([s.diff(v[2], y)-s.diff(v[1], z),
                         s.diff(v[0], z)-s.diff(v[2], x),
                         s.diff(v[1], x)-s.diff(v[0], y)])

    for value in curl(potential)-u:
        zero(value, 'actual compact-cutoff vector potential on its inner core')
    A = u.jacobian(X)
    zero(s.trace(A), 'incompressibility')
    w = curl(u)
    for value in w-s.Matrix([2*a, 0, 0]):
        zero(value, 'actual local vorticity')
    N = A*w
    for value in N-s.Matrix([2*a*q, 0, 0]):
        zero(value, 'nonzero internal stretching')
    zero(w.dot(N)-4*a*a*q, 'positive scalar stretching in the core')
    for value in w.jacobian(X)*u:
        zero(value, 'initial core transport')
    for value in w.applyfunc(lambda f: sum(s.diff(f, v, 2) for v in X)):
        zero(value, 'initial core diffusion, for any positive viscosity')
    zero(-s.trace(A*A)-(2*a*a-3*q*q/2), 'local canonical pressure Poisson source')
    return dict(velocity='(q x,-q y/2-a z,a y-q z/2)',
                vector_potential=str(potential), actual_curl=[str(v) for v in w],
                actual_stretching=[str(v) for v in N],
                cutoff='U=curl(chi potential), chi=1 on B1 and 0 outside B2',
                force=0, pressure_coupling_discarded=False,
                cutoff_transition_vorticity_discarded=False)


def packet_scaling():
    lam, E, c0, q0, V = s.symbols('lambda E c0 q0 V', positive=True)
    count = lam
    per_cell_energy = E*lam**2*lam**(-3)
    zero(count*per_cell_energy-E, 'one fixed original energy for all packets')
    tail = count*(q0*lam**4/4)*(V*lam**(-3))*(c0*lam**(-2))
    zero(tail-q0*V*c0/4, 'uniform positive actual source-tail lower bound')
    m = s.symbols('m', positive=True, integer=True)
    zero((m**3)/m-m**2, 'expanding-torus packet separation')
    return dict(lambda_choice='m^3, m>=2', cell_count='lambda',
                original_energy='E_seed, independent of lambda',
                initial_velocity_derivative_scale='lambda^(k+1)',
                source_scale='lambda^4', actual_prefix_time='c0/lambda^2',
                tail_lower_bound='q0 vol(B_(1/2)) c0/4',
                tail_threshold_condition='M<=q0 lambda^4/4',
                coupled_NS_common_time_proof='analytic W1-infinity Picard, periodicized Stokes kernel',
                cells_assumed_independent_after_initial_time=False,
                energy_only_uniform_source_tail_modulus_refuted=True,
                full_datum_threshold_refuted=False)


def entropy_and_record_clock():
    B, R, theta, r, z = s.symbols('B R theta r z', positive=True)
    F = r*s.log(r/B)-r+B
    d = 1-s.log(theta)
    remainder = F-r*(s.log(R/B)-d)
    zero(s.expand_log(remainder.subs(r, theta*R*z), force=True)
         -(theta*R*z*s.log(z)+B), 'record entropy lower bound for z>=1')
    clock, mass, d0 = s.symbols('clock mass d', positive=True)
    Y = mass*d0*(s.exp(clock/mass)-1)
    zero(s.diff(Y, clock)-(d0+Y/mass), 'actual-energy-clock Gronwall majorant')
    E0, nu, lam = s.symbols('E0 nu lambda', positive=True)
    zero((E0/lam)/(2*nu*(mass/lam))-E0/(2*nu*mass),
         'concentration respects the original-data exponent')
    K, h = s.symbols('K h', nonnegative=True)
    zero(2*((2*K+h)-K)-(2*K+h)-h, 'high mass paid by moving excess')
    eps = s.symbols('epsilon', positive=True)
    zero(eps**(-2)*eps**s.Rational(5, 2)-s.sqrt(eps),
         'actual p=2 pinched family has shrinking intense mass')
    return dict(logarithmic_price='I_B+nu int D_B<=int Z log(R/B)',
                logarithmic_price_requires_Hardy=False,
                moving_tail='int_(r>2(B+MH)) r<=2 int int (|N|-M)_+',
                persistent_mass_condition='relative high-vorticity mass>=m at each large running record',
                conditional_record_bound='R<=B exp((1-log theta) exp(E0/(2nu m)))',
                missing_branch='mass and scale of later record peaks both shrink',
                pinched_p2_intense_mass='O(epsilon^(1/2)), core width O(epsilon)',
                qualitative_uniform_integrability_is_critical_sparseness=False,
                BKM_bound_for_arbitrary_data='OPEN')


def main():
    print(json.dumps(dict(physical_seed=local_strain_rotation(), packets=packet_scaling(),
                          mass_history=entropy_and_record_clock(),
                          new_NS_simulation=False, new_critical_gain=False),
                     indent=2, sort_keys=True))


if __name__ == '__main__':
    main()
