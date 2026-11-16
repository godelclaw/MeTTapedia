"""Exact ingredients for a pointwise depletion obstruction in smooth 2D3C NS.

The smooth Euler norm-inflation theorem, existence and inviscid transfer
are analytic inputs, not certificates supplied by this checker. Optional
history auditing reads a completed Galerkin record and never evolves it.
"""
import argparse
import json
import math
from pathlib import Path

import sympy as s


def need(condition, message):
    if not condition:
        raise ValueError(message)


def zero(expression, message):
    need(s.simplify(expression) == 0, message)


def algebra():
    a, b, c, p, q = s.symbols("a b c p q", real=True)
    gradient = s.Matrix([[a, b, 0], [c, -a, 0], [p, q, 0]])
    omega = s.Matrix([q, -p, c-b])
    transverse = s.Matrix([q, -p])
    strain = (gradient[:2, :2]+gradient[:2, :2].T)/2
    zero((omega.T*gradient*omega)[0]-(transverse.T*strain*transverse)[0],
         "the full physical stretching retains the transverse strain")
    zero((s.Matrix([[p, q]])*transverse)[0],
         "the passive velocity contributes no separate vertical stretching")
    zero(strain.trace(), "horizontal incompressibility")

    j11, j12, j21, j22, e1, e2 = s.symbols(
        "j11 j12 j21 j22 e1 e2", real=True)
    jacobian = s.Matrix([[j11, j12], [j21, j22]])
    target_gradient = s.Matrix([-e2, e1])
    initial_gradient = jacobian.T*target_gradient
    reconstructed = jacobian.inv().T*initial_gradient
    for actual, desired in zip(reconstructed, target_gradient):
        zero(actual-desired, "the original pullback reconstructs the terminal gradient")
    zero((s.Matrix([[0, 1], [-1, 0]])*target_gradient-s.Matrix([e1, e2])).norm()**2,
         "the physical curl is aligned with the chosen positive-strain direction")

    # Directly reduce the full viscous equation; pressure is the parent's.
    t, x, y, z, nu = s.symbols("t x y z nu", real=True)
    v1, v2, theta, pressure = [s.Function(name)(t, x, y)
                               for name in ("v1", "v2", "theta", "pressure")]
    velocity = [v1, v2, theta]
    coordinates = [x, y, z]
    full = [s.diff(field, t)
            +sum(velocity[j]*s.diff(field, coordinates[j]) for j in range(3))
            +s.diff(pressure, coordinates[i])
            -nu*sum(s.diff(field, coordinate, 2) for coordinate in coordinates)
            for i, field in enumerate(velocity)]
    parent = [s.diff(field, t)+v1*s.diff(field, x)+v2*s.diff(field, y)
              +s.diff(pressure, coordinates[i])
              -nu*(s.diff(field, x, 2)+s.diff(field, y, 2))
              for i, field in enumerate([v1, v2])]
    passive = (s.diff(theta, t)+v1*s.diff(theta, x)+v2*s.diff(theta, y)
               -nu*(s.diff(theta, x, 2)+s.diff(theta, y, 2)))
    for actual, reduced in zip(full, parent+[passive]):
        zero(actual-reduced, "2D parent plus passive velocity solves the full equation")
    zero(sum(s.diff(velocity[j], coordinates[j]) for j in range(3))
         -s.diff(v1, x)-s.diff(v2, y), "full incompressibility has no scalar constraint")

    return {"physical_stretch_identity": True,
            "initial_pullback_reconstructs_terminal_direction": True,
            "viscous_parent_passive_reduction": True,
            "pressure_and_all_three_velocity_components_retained": True}


def scalar_bounds():
    # For M>=4, epsilon<=1/(100M), exp(x)<=1/(1-x), 0<=x<1.
    # The last analytic exponential inequality follows termwise from its series.
    initial_cap = s.Rational(1, 400)+s.Rational(16, 15)
    prefix_cap = s.Rational(1, 200)+s.Rational(8, 7)
    need(initial_cap < 2 and prefix_cap < 2, "original and prefix gradient caps")
    M = s.symbols("M", positive=True)
    epsilon = 1/(100*M)
    margin = s.factor((M-epsilon-M*(1+4*epsilon**2)/2)*5000*M)
    zero(margin-(2500*M**2-51), "positive-strain eigenvalue gives alpha>=M/2")
    need(margin.subs(M, 4)>0 and s.diff(margin, M)>0, "the margin holds for all M>=4")
    need(6<3**2, "2+sqrt(6)<5")
    C = s.symbols("C", nonnegative=True)
    zero(64*(C+1)/4-5*C-(11*C+16), "an arbitrary proposed pointwise constant fails")

    # Fourth powers check the two critical-entropy weight inequalities.
    d, om = s.symbols("delta omega", positive=True)
    weight1 = d/(d*d+om*om)**s.Rational(1, 4)
    weight2 = s.sqrt(d*om)/(d*d+om*om)**s.Rational(1, 4)
    zero(d**2-weight1**4-d**2*om**2/(d*d+om*om),
         "the first entropy-weight fourth-power deficit is nonnegative")
    zero(d**2-weight2**4-d**4/(d*d+om*om),
         "the second entropy-weight fourth-power deficit is nonnegative")
    phi = (d*d+om*om)**s.Rational(3, 4)-d**s.Rational(3, 2)
    zero(s.diff(phi, om)/om-s.Rational(3, 2)/(d*d+om*om)**s.Rational(1, 4),
         "the critical entropy has the stated tangential Hessian weight")
    zero(s.diff(phi, om, 2)-s.Rational(3, 2)*(d*d+om*om/2)/(d*d+om*om)**s.Rational(5, 4),
         "the radial entropy Hessian also stays positive")
    # Interpolation and Young exponents for the named enstrophy consumer.
    zero(s.Rational(7, 8)+s.Rational(3, 8)-s.Rational(5, 4),
         "interpolation retains the correct vorticity degree")
    zero(s.Rational(3, 8)*s.Rational(8, 3)-1, "Young absorbs the gradient square")
    zero(s.Rational(7, 8)*s.Rational(8, 5)-s.Rational(7, 5),
         "the unabsorbed enstrophy exponent is 7/5")
    zero(s.Rational(7, 5)-1-s.Rational(2, 5), "the log-enstrophy coefficient is integrable")
    return {"M_minimum": 4, "epsilon_upper": "1/(100M)",
            "original_gradient_upper": str(initial_cap),
            "Euler_prefix_vorticity_upper": str(prefix_cap),
            "Euler_alpha_lower": "M/2", "viscous_alpha_lower": "M/4",
            "viscous_prefix_vorticity_upper": 3,
            "pointwise_ratio_lower": "M/20",
            "BKM_prefix_upper": "3/M^3",
            "enstrophy_ODE_power": "7/5"}


def scaling():
    A, nu = s.symbols("A nu", positive=True)
    time_derivative, convection, pressure_gradient, laplacian = s.symbols(
        "time_derivative convection pressure_gradient laplacian")
    residual = time_derivative+convection+pressure_gradient-nu*laplacian
    transformed = (A**2*(time_derivative+convection+pressure_gradient)
                   -(A*nu)*(A*laplacian))
    zero(transformed-A**2*residual, "U=A u(x,At) has viscosity A nu")
    m, omega, alpha, dt = s.symbols("m omega alpha dt", positive=True)
    zero(A*m+s.sqrt(A*m*A*omega)-A*(m+s.sqrt(m*omega)),
         "the pointwise comparator scales with the directed strain")
    zero(A*alpha/(A*(m+s.sqrt(m*omega)))-alpha/(m+s.sqrt(m*omega)),
         "the obstruction ratio survives fixing the viscosity")
    zero(A*omega*(dt/A)-omega*dt, "the BKM integral is unchanged")
    return {"space_and_period_unchanged": True, "viscosity_after_scaling": "A nu",
            "pointwise_ratio_invariant": True, "BKM_integral_invariant": True,
            "full_initial_norms_not_uniform": True}


def history_audit(path):
    raw = json.loads(Path(path).read_text())
    config = raw["configuration"]
    records = raw["records"]
    need(raw["stop_reason"] == "requested_time", "the archived run completed its original horizon")
    need(config["n"] == 384 and config["delta_original"] == 10,
         "retain the original resolution and datum-fixed threshold")
    need(config["horizon"] == 1.5 and config["viscosity"] == .001,
         "retain the original horizon and viscosity")
    final = records[-1]
    need(final["time"] == config["horizon"], "final time")
    need(all(records[i]["time"] < records[i+1]["time"] for i in range(len(records)-1)),
         "the archived reports have increasing physical time")
    kinetic_residual = final["energy"]-raw["initial_energy"]+2*final["kinetic_loss"]
    need(math.isclose(kinetic_residual, final["kinetic_balance_residual"], abs_tol=1e-11),
         "kinetic work retains its factor two")
    entropy_residual = (final["critical_entropy"]+config["viscosity"]*final["critical_diffusion"]
                        -final["self_work"]-final["reference_work"]
                        -final["projection_work"]-final["spatial_quadrature_work"])
    need(math.isclose(entropy_residual, final["full_entropy_balance_residual"], abs_tol=1e-10),
         "the complete full-entropy balance retains projection and quadrature")
    cost = final["self_work"]-.5*config["viscosity"]*final["critical_diffusion"]
    need(math.isclose(cost, final["signed_critical_cost"], abs_tol=1e-10),
         "the completed signed cost retains the original diffusion fraction")
    lower_ratio = cost/(2*final["source_clock"])
    need(math.isclose(lower_ratio, final["cost_over_lower_original_strain_clock"], rel_tol=1e-12),
         "the old lower-clock diagnostic is unchanged")
    sampled_max = max(row["cost_over_lower_original_strain_clock"] for row in records)
    need(math.isclose(sampled_max, raw["sampled_max_cost_ratio"], abs_tol=1e-12),
         "the sampled maximum is a diagnostic of the archived reports")
    nu = config["viscosity"]
    grids = raw["oversampled_final_observation"]
    excess = {name: row["self_work_rate"]-.5*nu*row["critical_diffusion_rate"]
              for name, row in grids.items() if isinstance(row, dict)}
    need(math.isclose(excess["same_field_base_grid"], final["instantaneous_half_excess"], abs_tol=1e-10),
         "base-grid frozen-field quadrature reproduces the recorded rate")
    return {"completed": True, "time": final["time"], "steps": final["steps"],
            "signed_full_critical_cost": cost, "source_clock": final["source_clock"],
            "lower_clock_ratio": lower_ratio, "sampled_max_lower_clock_ratio": sampled_max,
            "full_entropy_balance_residual": entropy_residual,
            "kinetic_balance_residual": kinetic_residual,
            "frozen_field_half_excess": excess,
            "scope": "one finite Galerkin full-critical history; no transverse M+Q or continuum enclosure"}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--history", help="optional completed Galerkin JSON; read only")
    args = parser.parse_args()
    result = {"algebra": algebra(), "bounds": scalar_bounds(), "scaling": scaling(),
              "analytic_inputs_not_certified_here": [
                  "Elgindi-Masmoudi smooth-data Theorem 7.1 and torus Remark 7.4",
                  "smooth material flow and inverse bounds up to the first gradient crossing",
                  "smooth viscous solutions and C1 inviscid convergence for each fixed datum"],
              "scope": "exact ingredients; analytic positive-viscosity obstruction, not a regularity counterexample"}
    if args.history:
        result["completed_history"] = history_audit(args.history)
    print(json.dumps(result, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
