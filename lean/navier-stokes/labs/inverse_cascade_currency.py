#!/usr/bin/env python3
"""Exact constants comparing inverse-cascade norm growth and velocity L4 growth.

The PDE premises are energy decay and the original passive L4 bound. The
near-shear history is supplied by Palasek, arXiv:2509.18595v1, Theorem 1.1.
This checks the scalar implications, not that paper's PDE construction.
"""

import json
from fractions import Fraction as Q
from math import comb

import sympy as s


def need(condition, message):
    if not condition:
        raise AssertionError(message)


def main():
    # Constant Fourier coefficients of sin(x)^(2m) on a probability torus.
    sine_moment = lambda m: Q(comb(2 * m, m), 4**m)
    m2, m4 = sine_moment(1), sine_moment(2)
    need((m2, m4) == (Q(1, 2), Q(3, 8)), "shear moments")
    need(m4 / m2**2 == Q(3, 2), "exact shear flatness")

    # For u=shear+error, error L-infinity <= delta*shear amplitude.
    # Triangle inequalities and decreasing kinetic energy imply
    # ||u(t)||4 / ||u0||4 <= (m4^(1/4)+delta)/(sqrt(m2)-delta).
    delta = Q(1, 16)
    c4_upper, c2_lower = Q(4, 5), Q(7, 10)
    need(c4_upper**4 > m4, "upper fourth-root bound")
    need(c2_lower**2 < m2, "lower square-root bound")
    need(delta < c2_lower, "nonzero energy lower bound")
    velocity_ratio_upper = (c4_upper + delta) / (c2_lower - delta)
    need(velocity_ratio_upper == Q(23, 17), "velocity ratio bound")

    # a=Pi H, H(0)=u0, original passive bound ||a||4<=C||u0||4,
    # C>=1. With Fstar >= (1+C)^4 ||u0||4^4,
    # r^(1/4)<= (velocity_ratio+C)/(1+C).
    # This fraction decreases with C when velocity_ratio>1.
    need(velocity_ratio_upper > 1, "projection monotonicity")
    generated_ratio_upper = (velocity_ratio_upper + 1) / 2
    r_upper = generated_ratio_upper**4
    need(generated_ratio_upper == Q(20, 17), "generated norm ratio")
    need(r_upper == Q(160000, 83521) and r_upper < 2, "target-window r bound")

    # Conversely r>64 requires a full-velocity L4 ratio >4*sqrt(2)-1.
    activation_ratio = 4 * s.sqrt(2) - 1
    activation_fourth = s.expand(activation_ratio**4)
    need(activation_fourth == 1217 - 528 * s.sqrt(2), "activation factor")
    need(bool(activation_fourth > 470), "strict concentration threshold")

    # Effective velocity volume V=||u||2^4/||u||4^4. Energy decay gives
    # V(t)/V(0) <= ||u0||4^4/||u(t)||4^4 < 1/470 at activation.
    # Pure amplitude rescaling leaves V unchanged and cannot do this.
    A, E, F = s.symbols("A E F", positive=True)
    need(s.cancel((A**2 * E) ** 2 / (A**4 * F) - E**2 / F) == 0,
         "effective-volume amplitude invariance")

    print(json.dumps({
        "shear_second_moment": str(m2),
        "shear_fourth_moment": str(m4),
        "exact_shear_flatness": "3/2",
        "relative_error_at_most": str(delta),
        "velocity_L4_ratio_less_than": str(velocity_ratio_upper),
        "generated_r_less_than": str(r_upper),
        "generated_r_less_than_two": True,
        "activation_velocity_L4_ratio_greater_than": str(activation_ratio),
        "activation_fourth_power": str(activation_fourth),
        "activation_effective_volume_ratio_less_than": "1/470",
        "scope": "near-shear target window only; preceding cascade stages untested",
        "PDE_status": "analytic consequences of stated energy/passive premises",
    }, sort_keys=True, indent=2))


if __name__ == "__main__":
    main()
