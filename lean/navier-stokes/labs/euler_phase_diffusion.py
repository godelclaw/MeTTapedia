#!/usr/bin/env python3
"""Physical diffusion under particle/phase graph restriction.

Exact symbolic operator tests support the accompanying analytic chain-rule
identity. The Euler proof's auxiliary regularizer is not physical NS viscosity.
No nonlinear cascade exclusion or arbitrary-data estimate is asserted.
"""

import json
import sympy as s


def need(condition, message):
    if not condition:
        raise ArithmeticError(message)


def zero(expression, message):
    need(s.trigsimp(s.expand(expression)) == 0, message)


def main():
    y1, y2, y3, theta, t = s.symbols("y1 y2 y3 theta t", real=True)
    ys = (y1, y2, y3)
    k = s.symbols("k", integer=True, positive=True)
    nu, eta, ell = s.symbols("nu eta ell", positive=True)

    def graph(a):
        return a.subs(theta, k * y1)

    def d(a, j):
        return s.diff(a, ys[j]) + (k * s.diff(a, theta) if j == 0 else 0)

    def physical_lap(a):
        return sum(d(d(a, j), j) for j in range(3))

    def auxiliary_lap(a):
        return sum(s.diff(a, z, 2) for z in (*ys, theta))

    # Genuine slow label modulation: label frequency one, angular frequency one.
    slow = s.cos(y1) * s.sin(theta)
    zero(auxiliary_lap(slow) + 2 * slow, "auxiliary rate on slow profile")
    zero(graph(physical_lap(slow)) - s.diff(graph(slow), y1, 2),
         "physical graph Laplacian on the same slow profile")
    zero(physical_lap(slow) + (k**2 + 1) * slow
         + 2 * k * s.sin(y1) * s.cos(theta), "mixed derivative is retained")
    # The two physical sine modes have distinct NS damping rates for k>=2.
    mismatch = s.expand((2 * eta - nu * (k + 1)**2)
                        - (2 * eta - nu * (k - 1)**2))
    need(mismatch == -4 * nu * k, "no scalar viscosity matches both modes")
    x = s.symbols("x", real=True)
    actual_heat = (s.exp(-nu * (k + 1)**2 * t) * s.sin((k + 1) * x)
                   + s.exp(-nu * (k - 1)**2 * t) * s.sin((k - 1) * x)) / (2 * k)
    zero(s.diff(actual_heat, t) - nu * s.diff(actual_heat, x, 2),
         "the physical two-mode shear solves actual NS heat")
    zero(s.diff(actual_heat, x).subs(x, 0)
         - ((k + 1) * s.exp(-nu * (k + 1)**2 * t)
            + (k - 1) * s.exp(-nu * (k - 1)**2 * t)) / (2 * k),
         "actual derivative-sensitive damping")
    zero(s.diff(s.exp(-2 * eta * t) * s.cos(x) * s.sin(k * x) / k, x).subs(x, 0)
         - s.exp(-2 * eta * t), "auxiliary derivative misses physical high-frequency decay")

    # The graph kernel is not invariant under the independent regularizer.
    # Multiplication by e2 makes both reconstructed fields solenoidal.
    hidden = s.cos(y1) * s.sin(theta - k * y1)
    zero(graph(hidden), "zero physical observation")
    zero(graph(physical_lap(hidden)), "physical diffusion descends to the graph")
    zero(graph(auxiliary_lap(hidden)) - 2 * k * s.sin(y1),
         "auxiliary diffusion does not descend")
    zero(s.diff(2 * k * s.sin(y1), y2), "the spurious force is solenoidal")
    zero(s.diff(2 * k * s.sin(y1), y1) - 2 * k * s.cos(y1),
         "the spurious force has nonzero curl and survives pressure projection")

    # The same kernel defect has compact, solenoidal whole-space realizations.
    b = s.Function("b")(*ys)
    potential = b * s.sin(theta - k * y1)
    lifted_curl = s.Matrix([d(potential, 1), -d(potential, 0), 0])
    expected = s.Matrix([-2 * k * s.diff(b, y1, y2),
                         2 * k * s.diff(b, y1, 2), 0])
    for j in range(3):
        zero(graph(lifted_curl[j]), "whole-space physical observation vanishes")
        zero(graph(auxiliary_lap(lifted_curl[j])) - expected[j],
             "compact curl realization of the auxiliary defect")
    zero(sum(s.diff(expected[j], ys[j]) for j in range(3)),
         "the whole-space defect is exactly solenoidal")

    lm, lp = (k - 1)**2 + 1, (k + 1)**2 + 1
    lifted_heat = (s.exp(-eta * lm * t) * s.sin(theta - (k - 1) * y1)
                   + s.exp(-eta * lp * t) * s.sin(theta - (k + 1) * y1)) / 2
    zero(s.diff(lifted_heat, t) - eta * auxiliary_lap(lifted_heat),
         "complete independent auxiliary heat solution")
    amplitude = (s.exp(-eta * lm * t) - s.exp(-eta * lp * t)) / 2
    zero(graph(lifted_heat) - amplitude * s.sin(y1), "reconstructed nonzero shear")
    zero(amplitude.subs(t, 0), "initial reconstructed velocity is zero")
    zero(s.diff(amplitude, t).subs(t, 0) - 2 * eta * k,
         "initial spurious acceleration")

    # Correlated physical noise is rank three in the four lifted coordinates.
    noise = s.Matrix([[1, 0, 0], [0, 1, 0], [0, 0, 1], [k, 0, 0]])
    covariance = noise * noise.T
    need(covariance.rank() == 3, "physical lifted covariance rank")
    need(covariance * s.Matrix([-k, 0, 0, 1]) == s.zeros(4, 1),
         "the same noise preserves theta-k*y1")

    # A non-affine material map of an actual decaying unforced shear.
    x1, x2, x3 = s.symbols("x1 x2 x3", real=True)
    xs = (x1, x2, x3)
    c = s.symbols("c", real=True)
    shear_parameter = c * (1 - s.exp(-nu * t)) / nu
    zero(s.diff(shear_parameter, t) - c * s.exp(-nu * t), "actual material shear map")
    parent = c * s.exp(-nu * t) * s.sin(x2)
    zero(s.diff(parent, t) - nu * s.diff(parent, x2, 2), "actual parent NS heat equation")
    h = s.symbols("h", real=True)
    frame = s.Matrix([[1, h * s.cos(y2), 0], [0, 1, 0], [0, 0, 1]])
    need(frame.det() == 1, "material volume preservation")

    def curved_d(a, j):
        return d(a, j) - (h * s.cos(y2) * d(a, 0) if j == 1 else 0)

    a = (s.sin(y1) * s.cos(theta) + s.sin(y2) * s.sin(2 * theta)
         + s.cos(y3) * s.cos(theta))
    curved_lap = sum(curved_d(curved_d(a, j), j) for j in range(3))

    def curved_graph(b):
        return graph(b).subs({y1: x1 - h * s.sin(x2), y2: x2, y3: x3}, simultaneous=True)

    zero(curved_graph(curved_lap) - sum(s.diff(curved_graph(a), x, 2) for x in xs),
         "full non-affine physical Laplacian")
    expanded = ((1 + h**2 * s.cos(y2)**2) * d(d(a, 0), 0)
                - 2 * h * s.cos(y2) * s.diff(d(a, 0), y2)
                + h * s.sin(y2) * d(a, 0)
                + s.diff(a, y2, 2) + s.diff(a, y3, 2))
    zero(curved_lap - expanded, "the non-affine first derivative term is retained")

    # Complete increment equation, including ell, advection and pressure.
    W = s.Matrix([t * s.sin(theta), y1 * s.cos(theta),
                  y2 * s.sin(2 * theta) + y3**2 * s.cos(theta)])
    q = y1 * y2 * s.cos(theta) + y3 * s.sin(theta)

    def flat_push(a):
        return graph(a).subs({y1: x1 / ell, y2: x2 / ell, y3: x3 / ell}, simultaneous=True)

    velocity = W.applyfunc(lambda a: ell * flat_push(a))
    pressure = ell**2 * flat_push(q)
    lhs = velocity.diff(t) + velocity.jacobian(xs) * velocity
    lhs += s.Matrix([s.diff(pressure, x) for x in xs])
    lhs -= nu * velocity.applyfunc(lambda a: sum(s.diff(a, x, 2) for x in xs))
    rhs = W.diff(t) + s.Matrix([sum(W[j] * d(W[i], j) for j in range(3))
                               for i in range(3)])
    rhs += s.Matrix([d(q, j) for j in range(3)])
    rhs -= nu / ell**2 * W.applyfunc(physical_lap)
    for a in lhs - rhs.applyfunc(lambda a: ell * flat_push(a)):
        zero(a, "full physical increment residual")
    zero(sum(s.diff(velocity[j], xs[j]) for j in range(3))
         - flat_push(sum(d(W[j], j) for j in range(3))), "divergence transfer")

    print(json.dumps({
        "slow_profile_auxiliary_rate": "2*eta",
        "slow_profile_physical_rates": ["nu*(k-1)^2", "nu*(k+1)^2"],
        "scaled_physical_gradient_at_origin": "((k+1)*exp(-nu*(k+1)^2*t)+(k-1)*exp(-nu*(k-1)^2*t))/(2*k)",
        "graph_kernel_auxiliary_output": "2*k*sin(y1)*e2",
        "graph_kernel_physical_output": "0",
        "physical_noise_rank": 3,
        "non_affine_connection_term_retained": True,
        "complete_increment_scale_and_pressure_checked": True,
        "physical_fast_diffusion_coefficient": "nu*k^2*|F^(-T)m0|^2/ell^2",
        "scope": "exact operator fixtures; general chain rule analytic; no NS cascade exclusion",
    }, sort_keys=True, indent=2))


if __name__ == "__main__":
    main()
