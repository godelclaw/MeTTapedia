"""Exact swirl equations, a viscous NS history, and hidden-phase sources.

The phase fixtures are kinematic fields, not constructed NS histories.
The swirl column is an actual local unforced solution, with infinite
whole-space energy because it is independent of the axial coordinate.
"""

import hashlib
import json
from pathlib import Path

import sympy as s


def zero(value):
    entries = value if isinstance(value, s.MatrixBase) else [value]
    return all(s.simplify(entry) == 0 for entry in entries)


def angular_mean(field, xyz, radius, angle):
    x, y, _ = xyz
    c, sn = s.cos(angle), s.sin(angle)
    co_rotate = s.Matrix([[c, sn, 0], [-sn, c, 0], [0, 0, 1]])
    sampled = field.subs({x: radius * c, y: radius * sn}, simultaneous=True)
    return (co_rotate * sampled).applyfunc(
        lambda entry: s.simplify(s.integrate(s.expand_trig(s.expand(entry)),
                                            (angle, 0, 2 * s.pi)) / (2 * s.pi))
    )


def main():
    radius, z, time = s.symbols("r z t", real=True)
    delta = s.symbols("delta", real=True)
    field = s.Function("S")(time, radius, z)
    radial = s.Function("V")(time, radius, z)
    axial = s.Function("W")(time, radius, z)
    circulation = radius * field
    circle_op = (s.diff(circulation, time)
                 + (radial + 1 / radius) * s.diff(circulation, radius)
                 + axial * s.diff(circulation, z)
                 - s.diff(circulation, radius, 2)
                 - delta**2 * s.diff(circulation, z, 2))
    swirl_op = (s.diff(field, time)
                + (radial - 1 / radius) * s.diff(field, radius)
                + axial * s.diff(field, z)
                - s.diff(field, radius, 2) - delta**2 * s.diff(field, z, 2)
                + (radial / radius + 1 / radius**2) * field)
    assert zero(circle_op - radius * swirl_op)
    wrong_drift = swirl_op + 2 / radius * s.diff(field, radius)
    missing_reaction = swirl_op - field / radius**2
    assert not zero(circle_op - radius * wrong_drift)
    assert not zero(circle_op - radius * missing_reaction)

    # This is the physical positive-viscosity solution from the CIV lab.
    frequency, viscosity = s.symbols("N nu", positive=True)
    d = 1 + 4 * viscosity * frequency**2 * time
    swirl = frequency * d**-2 * radius * s.exp(-frequency**2 * radius**2 / d)
    pressure = -s.exp(-2 * frequency**2 * radius**2 / d) / (4 * d**3)
    assert zero(s.diff(swirl, time) - viscosity * (
        s.diff(swirl, radius, 2) + s.diff(swirl, radius) / radius - swirl / radius**2))
    assert zero(s.diff(pressure, radius) - swirl**2 / radius)
    assert zero(swirl.subs(radius, 0))

    # A real angular defect can generate swirl of either sign.
    x, y, z = s.symbols("x y z", real=True)
    angle = s.symbols("theta", real=True)
    phase = s.symbols("sigma", real=True)
    radius = s.symbols("r", positive=True)
    xyz = (x, y, z)
    amplitude = 2 * s.sin(frequency * z) / frequency
    defect = s.Matrix([amplitude * x, -amplitude * y, x*x - y*y + phase*x*y])
    assert zero(sum(s.diff(defect[i], xyz[i]) for i in range(3)))
    assert zero(angular_mean(defect, xyz, radius, angle))
    nonlinear = defect.jacobian(xyz) * defect
    force = -angular_mean(nonlinear, xyz, radius, angle)
    expected = s.Matrix([
        -amplitude**2 * radius - radius**3 * s.cos(frequency * z),
        phase / 2 * radius**3 * s.cos(frequency * z),
        -2 * amplitude * radius**2,
    ])
    assert zero(force - expected)
    reflection = s.diag(1, -1, 1)
    assert zero(reflection * defect.subs(y, -y) - defect.subs(phase, -phase))

    norm_squared = (defect.T * defect)[0]
    gradient = defect.jacobian(xyz)
    gradient_squared = sum(entry**2 for entry in gradient)
    scalar_field = lambda scalar: s.Matrix([0, 0, scalar])
    energy = angular_mean(scalar_field(norm_squared), xyz, radius, angle)[2]
    derivative_energy = angular_mean(scalar_field(gradient_squared), xyz, radius, angle)[2]
    assert zero(energy.subs(phase, 1) - energy.subs(phase, -1))
    assert zero(derivative_energy.subs(phase, 1) - derivative_energy.subs(phase, -1))
    assert zero(force[1].subs(phase, 1) + force[1].subs(phase, -1))
    assert not zero(force[1].subs(phase, 1))
    derivative_sample = s.simplify(s.diff(force[1], z).subs(
        {radius: s.Rational(1, 2), z: s.pi / (2 * frequency)}))
    assert zero(derivative_sample + phase * frequency / 16)

    # The all-prefix time barrier pays the prescribed amplitude.
    remaining_time, eta, allowance, source = s.symbols("s eta C K", positive=True)
    barrier = (allowance * remaining_time**(-eta)
               + source / (s.Rational(1, 2) - eta) * remaining_time**(-s.Rational(1, 2)))
    assert zero(-s.diff(barrier, remaining_time) - eta / remaining_time * barrier
                - source * remaining_time**(-s.Rational(3, 2)))

    print(json.dumps({
        "status": "pass",
        "source_sha256": hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
        "circulation_to_swirl_identity": True,
        "wrong_drift_and_missing_reaction_detected": True,
        "viscous_swirl_column": "actual local unforced NS; infinite whole-space energy",
        "column_domain": "nu>0, N>0, t>=0, r>=0",
        "phase_fixture_scope": "kinematic solenoidal zero-angular-mean fields",
        "mean_force_radial_angular_axial": [str(s.factor(entry)) for entry in force],
        "opposite_phase_equal_angular_energy_and_derivative_energy": True,
        "opposite_phase_opposite_nonzero_angular_force": True,
        "angular_force_axial_derivative_sample": str(derivative_sample),
        "time_barrier_ode": True,
        "time_barrier_domain": "0<eta<1/2, s>0",
        "no_unforced_singularity_or_arbitrary_history_claim": True,
    }, indent=2))


if __name__ == "__main__":
    main()
