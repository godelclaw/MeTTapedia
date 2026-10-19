"""Actual local unforced histories testing vorticity and energy signs.

These fields have infinite whole-space energy. They test local identities,
not admissible whole-space singularities or arbitrary-data regularity.
"""

import hashlib
import json
from pathlib import Path

import sympy as s


x, y, z, t = s.symbols("x y z t", real=True)
xyz = (x, y, z)


def zero(value):
    entries = value if isinstance(value, s.MatrixBase) else [value]
    return all(s.simplify(entry) == 0 for entry in entries)


def gradient(f):
    return s.Matrix([s.diff(f, q) for q in xyz])


def laplacian(f):
    return sum((s.diff(f, q, 2) for q in xyz), s.zeros(3, 1)) if isinstance(
        f, s.MatrixBase) else sum(s.diff(f, q, 2) for q in xyz)


def curl(v):
    return s.Matrix([s.diff(v[2], y) - s.diff(v[1], z),
                     s.diff(v[0], z) - s.diff(v[2], x),
                     s.diff(v[1], x) - s.diff(v[0], y)])


def check_history(u, p, nu):
    du = u.jacobian(xyz)
    omega = curl(u)
    dw = omega.jacobian(xyz)
    assert zero(sum(du[i, i] for i in range(3)))
    assert zero(u.diff(t) + du * u - nu * laplacian(u) + gradient(p))
    assert zero(omega.diff(t) + dw * u - du * omega - nu * laplacian(omega))
    energy = (omega.T * omega)[0]
    dissipation = sum(entry**2 for entry in dw)
    stretching = (omega.T * du * omega)[0]
    balance = (s.diff(energy, t) + (gradient(energy).T * u)[0]
               - nu * laplacian(energy) + 2 * nu * dissipation - 2 * stretching)
    assert zero(balance)
    return omega, energy, dissipation, stretching


def unit_ball_integral(poly):
    # The same exact polynomial-ball moment formula as the mixed-stretching lab.
    result = 0
    for powers, coefficient in s.Poly(s.expand(poly), *xyz).terms():
        if any(power % 2 for power in powers):
            continue
        numerator = s.prod(s.gamma(s.Rational(power + 1, 2)) for power in powers)
        denominator = s.gamma(s.Rational(sum(powers) + 5, 2))
        result += coefficient * numerator / denominator
    return s.factor(result)


def main():
    nu, frequency, strain, rotation = s.symbols("nu N a b0", positive=True)
    d = 1 + 4 * nu * frequency**2 * t
    q = frequency * s.exp(-frequency**2 * (x*x + y*y) / d) / d**2
    column = s.Matrix([-q*y, q*x, 0])
    pressure = -s.exp(-2 * frequency**2 * (x*x + y*y) / d) / (4*d**3)
    omega, energy, dissipation, stretching = check_history(column, pressure, nu)
    assert zero(stretching)
    sample = {x: s.Rational(1, 2), y: 0, z: 0, t: 0, frequency: 1, nu: 1}
    assert s.simplify(dissipation.subs(sample)) > 0
    missing_diffusion_cost = -2 * nu * dissipation
    assert not zero(missing_diffusion_cost.subs(sample))

    b = rotation * s.exp(strain * t)
    affine = s.Matrix([-strain*x/2 - b*y, -strain*y/2 + b*x, strain*z])
    affine_pressure = -((strain**2/4 - b*b)*(x*x + y*y) + strain**2*z*z)/2
    om, en, dis, stretch = check_history(affine, affine_pressure, nu)
    assert zero(om - s.Matrix([0, 0, 2*b]))
    assert zero(dis)
    assert zero(stretch - 4 * strain * b*b)
    assert not zero(stretch)

    # This cutoff is C3 across the unit sphere, enough for this integral test.
    chi = (1 - x*x - y*y - z*z)**4
    local_energy = unit_ball_integral(chi**2 * en)
    local_stretching = unit_ball_integral(chi**2 * stretch)
    transport_flux = unit_ball_integral((gradient(chi**2).T * affine)[0] * en)
    assert zero(transport_flux)
    assert zero(s.diff(local_energy, t) - 2 * local_stretching)
    assert not zero(s.diff(local_energy, t))

    # Polynomial heat shear: diffusion imports enstrophy through the cutoff.
    # This is an exact unforced history, not a finite-energy whole-space datum.
    shear = s.Matrix([y**3 + 6*nu*t*y, 0, 0])
    sh_omega, sh_energy, sh_dissipation, sh_stretching = check_history(shear, 0, nu)
    assert zero(sh_stretching)
    sh_local_energy = unit_ball_integral(chi**2 * sh_energy)
    sh_local_dissipation = unit_ball_integral(chi**2 * sh_dissipation)
    sh_diffusion_work = unit_ball_integral(sum(
        s.diff(chi**2, q) * (sh_omega.T * sh_omega.diff(q))[0] for q in xyz))
    sh_transport_work = unit_ball_integral((gradient(chi**2).T * shear)[0] * sh_energy)
    sh_energy_rate = s.diff(sh_local_energy, t)
    assert zero(sh_transport_work)
    assert zero(sh_energy_rate + 2*nu*sh_local_dissipation
                + 2*nu*sh_diffusion_work - sh_transport_work)
    sh_initial = {nu: 1, t: 0}
    assert sh_energy_rate.subs(sh_initial) > 0
    assert sh_local_dissipation.subs(sh_initial) > 0
    assert sh_diffusion_work.subs(sh_initial) < 0
    assert not zero((sh_energy_rate + 2*nu*sh_local_dissipation).subs(sh_initial))
    # At nu=1,t=0, the original annular C1 bound K=3 holds on the unit ball.
    square_cost = unit_ball_integral((gradient(chi).T * gradient(chi))[0])
    sh_young_slack = (sh_local_dissipation/2 + 48*3**2*square_cost
                      - 2*abs(sh_diffusion_work.subs(sh_initial)))
    assert s.simplify(sh_young_slack) > 0

    print(json.dumps({
        "status": "pass",
        "source_sha256": hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
        "scope": "actual local unforced NS histories; infinite whole-space energy",
        "viscous_column_domain": "nu>0, N>0, t>=0, all spatial points including axis",
        "column_momentum_and_vorticity_equations": True,
        "column_dissipation_coefficient_two_checked": True,
        "affine_domain": "nu>0, a>0, b0>0, all real times and spatial points",
        "affine_momentum_and_vorticity_equations": True,
        "affine_vorticity": [str(entry) for entry in om],
        "affine_positive_stretching": str(s.factor(stretch)),
        "compact_cutoff_scope": "chi=(1-|x|^2)^4 in unit ball, zero outside; C3",
        "affine_local_energy": str(local_energy),
        "affine_integrated_transport_flux": str(transport_flux),
        "affine_local_energy_derivative_equals_twice_stretching": True,
        "heat_shear_domain": "nu>0, all real times and spatial points",
        "heat_shear_momentum_and_vorticity_equations": True,
        "heat_shear_local_energy_rate": str(sh_energy_rate),
        "heat_shear_dissipation": str(sh_local_dissipation),
        "heat_shear_diffusion_work": str(sh_diffusion_work),
        "heat_shear_transport_work": str(sh_transport_work),
        "heat_shear_full_local_energy_identity": True,
        "heat_shear_diffusion_young_slack_at_nu_one_t_zero_K_three": str(sh_young_slack),
        "no_finite_energy_singularity_claim": True,
    }, indent=2))


if __name__ == "__main__":
    main()
