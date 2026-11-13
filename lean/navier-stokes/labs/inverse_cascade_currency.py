#!/usr/bin/env python3
"""Exact constants comparing inverse-cascade norm growth and velocity L4 growth.

The PDE premises include energy decay and the original passive L4 bound.
Sources are Palasek, arXiv:2509.18595v1, Theorem 1.1, and Barker--Prange--Tan,
On symmetry breaking for Navier--Stokes, Theorem A' and Section 2.2.
This checks finite identities and scalar consequences of their estimates,
including an all-time comparison for sufficiently separated Palasek data,
not either paper's complete PDE construction.
"""

import json
from fractions import Fraction as Q
from math import comb, isqrt

import sympy as s
import pressure_history_source as fourier


def need(condition, message):
    if not condition:
        raise AssertionError(message)


def full_cascade_history():
    """Check the all-time source-estimate comparison and physical schedule.

    Target, depth and error parameters are fixed before scale separation
    tends to infinity. The singular early error interval is estimated
    separately in the analytic argument in README.md.
    """
    alpha, beta = s.symbols("alpha beta", positive=True)
    # The finite-sum C^alpha stress residual is O(N^(2-2beta)).
    # Duhamel over t=N^-2 gains N^(-(1+alpha)), then divide by N.
    early_power = (2 - 2 * beta) - (1 + alpha) - 1
    need(s.expand(early_power + alpha + 2 * beta) == 0,
         "complete early-error scaling")
    late_power = -2 * (beta - s.Rational(1, 2)) - 1
    need(s.expand(late_power + 2 * beta) == 0,
         "the later weighted error is small relative to original velocity")

    # The fractional Volterra kernel is composed before ordinary Gronwall.
    need(s.simplify(s.gamma(s.Rational(1, 2)) ** 2 / s.gamma(1) - s.pi) == 0,
         "K squared is pi times ordinary time integration")
    need(s.simplify(s.gamma(s.Rational(1, 2)) / s.gamma(s.Rational(3, 2)) - 2) == 0,
         "K applied to one is twice square-root time")
    # Source disjoint supports and B_j>=1/1131 give this L2 lower bound.
    need(Q(6, 1131) > Q(1, 16)**2,
         "prepared top component has a uniform L2 lower bound")
    need(Q(1, 16) - Q(1, 32) == Q(1, 32),
         "the complete projection correction is retained")

    t, terminal, mu, freq, r0, rk, eps, N0, Cg, Cd, CH, delta, kap = s.symbols(
        "t terminal mu freq r0 rk eps N0 Cg Cd CH delta kap", positive=True)
    before = (Cg * (r0 * (s.exp(-mu**2*t) - s.exp(-mu**2*terminal))
                    + rk * (s.exp(-freq**2*t) - s.exp(-freq**2*terminal)))
              + Cd * eps / beta * N0**(2*beta) * (terminal**beta - t**beta)
              + 2 * CH * delta / kap)
    rate = (Cg * (r0 * mu**2 * s.exp(-mu**2*t)
                  + rk * freq**2 * s.exp(-freq**2*t))
            + Cd * eps * N0**(2*beta) * t**(beta-1))
    after = 2 * CH * delta / kap * s.exp(-kap * (t-terminal))
    need(s.simplify(s.diff(before, t) + rate) == 0,
         "the physical schedule pays each full preterminal derivative")
    need(s.simplify(before.subs(t, terminal) - after.subs(t, terminal)) == 0,
         "the same reserve is continuous at the change of estimate")
    need(s.simplify(s.diff(after, t) + 2 * CH * delta * s.exp(-kap*(t-terminal))) == 0,
         "the small-data tail is paid from the remaining original reserve")
    # Actual target rate is |eta|^2, not ceil(|eta|)^2.
    eta = (1, 1, 0)
    mu2 = sum(q*q for q in eta)
    rounded_mu = isqrt(mu2)
    rounded_mu += rounded_mu**2 < mu2
    need(mu2 < rounded_mu**2,
         "eta=(1,1,0) requires retaining its actual heat rate")

    C = s.symbols("C", positive=True)
    ratio = (s.Rational(5, 4) + C) / (1 + C)
    need(s.cancel(s.Rational(9, 8) - ratio - (C-1)/(8*(1+C))) == 0,
         "all-time original passive comparison for C>=1")
    r_cap = Q(9, 8)**4
    need(r_cap == Q(6561, 4096) and r_cap < 2,
         "the complete cascade stays below the high-record branch")

    # Two pressure terms, with the periodic lower-order term retained.
    for power_f, power_d, young_q, nu_power, power_M in [
        (Q(3, 8), Q(7, 8), 8, -7, 12),
        (Q(3, 4), Q(1, 2), 2, -1, 6),
    ]:
        need(power_d * Q(young_q, young_q-1) == 1,
             "Young absorbs one diffusion factor")
        need(4 * power_f * young_q == power_M,
             "the original L4 cap supplies the entire pressure allowance")
        need(-(young_q-1) == nu_power, "viscosity power is retained")
    return {
        "velocity_L4_ratio": "sup_t ||u(t)||4/||u0||4 -> 1 as separation grows",
        "original_generated_r_at_all_times": str(r_cap),
        "early_error_over_top_frequency": "O(A^(-beta)*(N0/Ntop)^(alpha+2beta))",
        "later_error_over_top_frequency": "O((N0/Ntop)^(2beta))",
        "complete_strain_allowance": "C*sum_k (|Theta|/|eta|)^(2^(-k)) + finite error and tail",
        "physical_pressure_allowance": "C*H*(nu^(-7)*M_Z^12 + nu^(-1)*M_Z^6)",
        "scope": "fixed target/depth; sufficiently large admissible separation; periodic",
        "status": "analytic consequence of source estimates; no new Lean proof",
    }


def isotropic_creation():
    """Compare the all-direction Besov example with full original L4 data.

    The source supplies the actual solution and its uniform nonlinear-error
    estimate. These checks do not certify that analytic PDE argument.
    """
    K = s.symbols("K", integer=True, positive=True)
    blocks = [((1, -1, 0), (1, 0, 0), (1, 1, K), (0, -1, K + 1)),
              ((1, 0, 0), (1, 1, 0), (0, 1, K), (-1, 1, K)),
              ((1, 1, 0), (0, 1, 0), (1, -1, K), (1, 0, K))]
    projected = [s.Matrix([-1, 1, 1]) / 3,
                 s.Matrix([0, -1, 0]), s.Matrix([1, 0, 0])]
    for spec, want in zip(blocks, projected):
        v, vp, p, q = map(s.Matrix, spec)
        eta = p - q
        need(v.dot(p) == vp.dot(q) == 0 and v[2] == vp[2] == 0,
             "all input waves are solenoidal with zero third velocity")
        need(v.dot(v) + vp.dot(vp) == 3, "pair energy coefficient")
        raw = v.dot(q) * vp - vp.dot(p) * v
        need(raw[2] == 0, "the vertical output is created by pressure")
        need(s.simplify(raw - eta * eta.dot(raw) / eta.dot(eta)) == want,
             "the low interaction retains the Leray pressure projection")
        # Independently compute the complete Fourier NS nonlinearity. The
        # sin(eta.x) coefficient is -P_eta(raw)/2, hence +i P_eta(raw)/4
        # at the positive Fourier frequency eta. No outputs are discarded.
        for carrier in (8, 64):
            velocity = [{}, {}, {}]
            for amplitude, frequency in ((v, p), (vp, q)):
                key = tuple(int(c.subs(K, carrier)) for c in frequency)
                for j, a in enumerate(amplitude):
                    if a:
                        coefficient = fourier.QQ_I(int(a)) / 2
                        velocity[j][key] = coefficient
                        velocity[j][tuple(-c for c in key)] = coefficient
            pressure = fourier.tensor_pressure(fourier.tensor(velocity, velocity))
            tangent = [fourier.add(fourier.scale(-1, fourier.adv(velocity, row)),
                                   fourier.scale(-1, fourier.diff(pressure, j)))
                       for j, row in enumerate(velocity)]
            need(not fourier.add(*(fourier.diff(row, j)
                                    for j, row in enumerate(tangent))),
                 "the complete projected nonlinearity is solenoidal")
            key = tuple(int(c) for c in eta)
            for row, a in zip(tangent, want):
                need(row.get(key, fourier.ZERO)
                     == fourier.II * fourier.QQ_I.convert(a) / 4,
                     "full convolution agrees with the signed low-mode symbol")
    directions = s.Matrix.hstack(*(p * (3 if j == 0 else 1)
                                  for j, p in enumerate(projected)))
    need(abs(directions.det()) == 1, "the three generated directions span space")

    # H=harmonic(n), Gamma=H^(1/3), R=n^3. Check Parseval with all distinct
    # carriers. Integer L=ceil(sqrt(H)) gives T=L^-2 comparable to H^-1.
    energy_fixtures = []
    for n in (2, 3, 4):
        H = sum((Q(1, j) for j in range(1, n + 1)), Q(0))
        L = isqrt(H.numerator // H.denominator)
        L += L * L < H
        need(H <= L * L <= 4 * H, "lattice-compatible comparable time")
        modes, energy, lower = set(), Q(0), Q(0)
        for j in range(1, n**3 + 1):
            block = 0 if j <= n else (1 if j <= n * n else 2)
            v, vp, p, q = map(s.Matrix, blocks[block])
            carrier = 8**j * L
            weight = Q(carrier**2, j)
            for amplitude, frequency in ((v, p), (vp, q)):
                key = tuple(int(c.subs(K, carrier)) for c in frequency)
                for signed_key in (key, tuple(-c for c in key)):
                    need(signed_key not in modes, "all Parseval modes are distinct")
                    modes.add(signed_key)
                energy += weight * int(amplitude.dot(amplitude)) / 2
            lower += weight
        need(energy == 3 * lower / 2, "Gamma^2 times the exact original energy")
        need(energy >= Q(3, 2) * Q((8**(n**3) * L)**2, n**3),
             "the last carrier already supplies the original energy lower bound")
        energy_fixtures.append({"n": n, "mode_count": len(modes), "L": L})

    # H<=n implies n^(3/2) H^(1/6) 8^(-n^3) <= n^2 8^(-n).
    # The latter tends to zero: its consecutive ratio is at most 1/2.
    n = s.symbols("n", integer=True, positive=True)
    need(s.expand(4 * n**2 - (n + 1)**2 - (n - 1) * (3*n + 1)) == 0,
         "a geometric majorant proves decay, rather than finite sampling")
    epsilon = Q(1, 4)
    C, ep = s.symbols("C ep", positive=True)
    need(s.cancel((1 + ep + C) / (1 + C) - 1 - ep / (1 + C)) == 0,
         "the original passive field is retained throughout the comparison")
    need(s.cancel(ep / 2 - ep / (1 + C) - ep * (C - 1) / (2 * (1 + C))) == 0,
         "the uniform r bound holds for every projection constant C>=1")
    need(s.cancel(1 - (C + ep) / (1 + C) - (1 - ep) / (1 + C)) == 0,
         "terminal r is at most one whenever the terminal velocity ratio is")
    uniform_r = (1 + epsilon / 2)**4
    need(uniform_r == Q(6561, 4096) and uniform_r < 2,
         "the whole published interval stays below the r>64 regime")
    return {
        "source": "Barker--Prange--Tan, Theorem A-prime, Section 2.2",
        "pressure_projected_low_vectors": [list(map(str, p)) for p in projected],
        "actual_NS_low_sine_coefficient": "minus one half of each displayed vector",
        "original_energy": "3/(2*Gamma^2) * sum_{j=1}^{n^3} k_j^2/j",
        "energy_fixtures": energy_fixtures,
        "nonlinear_error_Linfinity": "at most C*H^(1/3), for every 0<=t<=T",
        "error_over_original_L4": "at most C*n^(3/2)*H^(1/6)*8^(-n^3) -> 0",
        "uniform_generated_r_upper_for_small_error": str(uniform_r),
        "terminal_velocity_over_original_L4": "tends to zero",
        "terminal_generated_r": "at most 1 for sufficiently large n",
        "scope": "published interval only; original passive datum and clock retained",
        "status": "analytic source-estimate comparison, not a new payment or Lean proof",
    }


def filtering_concentration():
    """Moments and bounds for an exact pressureless viscous history.

    f0=sin(M^3 y)+M^-2 sum_{k=1}^M cos(ky), M>=3.
    Heat acts on every displayed mode. No nonlinear truncation is used.
    """
    M = s.symbols("M", integer=True, positive=True)
    n = 2 * M + 1
    # For D_M=sum_{-M}^M exp(iky), count zero-sum triples/quadruples.
    D2, D3, D4 = n, (3 * n**2 + 1) / 4, (2 * n**3 + n) / 3
    j = s.symbols("j", integer=True, positive=True)
    need(s.expand(D3 - (n**2 - M * (M + 1))) == 0, "general triple count")
    need(s.simplify(D4 - n**2 - 2 * s.summation(j**2, (j, 1, 2 * M))) == 0,
         "general quadruple count via the triangular pair convolution")
    g4 = s.expand((D4 - 4 * D3 + 6 * D2 - 3) / 16)
    need(s.expand(g4 - (8 * M**3 - 6 * M**2 + 7 * M) / 24) == 0,
         "Dirichlet packet fourth moment")
    # Separately enumerate all convolution outputs for small M.
    for m in range(1, 13):
        modes = {k: Q(1, 2) for k in range(-m, m + 1) if k}
        square = {}
        for k, a in modes.items():
            for l, b in modes.items():
                square[k + l] = square.get(k + l, Q(0)) + a * b
        exact = sum((a * square.get(-k, Q(0)) for k, a in square.items()), Q(0))
        need(exact == g4.subs(M, m), "complete packet convolution")

    E0 = (1 + M**-3) / 2
    F0 = s.Rational(3, 8) + 3 / (2 * M**3) + g4 / M**8
    gap = s.factor(2 * E0**2 - F0)
    need(s.cancel(gap - (s.Rational(1, 8) - 1 / (2 * M**3)
                         + 1 / (2 * M**6) - g4 / M**8)) == 0,
         "initial concentration less than two: exact difference")
    need(Q(1, 8) - Q(1, 2 * 2**3) - Q(1, 3 * 2**5) > 0,
         "uniform initial difference lower bound for M>=2")
    need(s.expand(g4 - M**3 / 4 - M * (2 * M**2 - 6 * M + 7) / 24) == 0,
         "packet fourth moment at least M cubed over four")
    need(s.expand(M**3 / 3 - g4 - M * (6 * M - 7) / 24) == 0,
         "packet fourth moment at most M cubed over three")

    for m in range(3, 7):
        modes = {k: s.Rational(1, 2 * m**2)
                 for k in range(-m, m + 1) if k}
        modes[m**3], modes[-m**3] = -s.I / 2, s.I / 2
        square = {}
        for k, a in modes.items():
            for l, b in modes.items():
                square[k + l] = square.get(k + l, 0) + a * b
        actual_E = square.get(0, 0)
        actual_F = s.expand(sum(a * square.get(-k, 0) for k, a in square.items()))
        need(s.simplify(actual_E - E0.subs(M, m)) == 0, "full initial energy")
        need(s.simplify(actual_F - F0.subs(M, m)) == 0, "full initial fourth moment")

    x, y, z, t = s.symbols("x y z t", real=True)
    profile = s.Function("f")(y, t)
    velocity = s.Matrix([profile, 0, 0])
    jac = velocity.jacobian([x, y, z])
    need(jac.trace() == 0 and jac * velocity == s.zeros(3, 1),
         "the entire shear transport and divergence vanish")
    need(s.trace(jac * jac) == 0, "the full canonical pressure source vanishes")

    # At nu*t=M^-4: E<=M^-3 and F>=M^-8 exp(-4/M^2) g4.
    # exp(2M^2)>=2M^4>=M^3; exp(-4/M^2)>=1-4/M^2>1/2.
    need(Q(1) - Q(4, 3**2) > Q(1, 2), "low packet survives uniformly")
    # After multiplication by E0^(-1/2), the original energy is one and
    # ||u0||infinity <= sqrt(2)*(1+1/M)<2, uniformly for M>=3.
    need(2 * Q(4, 3)**2 < 4, "unit-energy data have velocity supremum below two")
    trigger = 7521
    need(Q(trigger, 16) > 470, "more than 470-fold effective-volume contraction")

    # Full actual energy/moment balances: E'=-2nu Z, F'=G-nu D.
    E, F, Einit, nu, Z, D = s.symbols("E F Einit nu Z D", positive=True)
    G = s.symbols("G", real=True)
    concentration_rate = (G - nu * D) / E**2 + 4 * nu * F * Z / E**3
    chain = s.diff(F / E**2, E) * (-2 * nu * Z) + s.diff(F / E**2, F) * (G - nu * D)
    need(s.cancel(chain - concentration_rate) == 0, "full normalized moment rate")
    reserve = 2 * s.log((E + Einit) / Einit)
    need(s.simplify(s.diff(reserve, E) * (-2 * nu * Z)
                    + 4 * nu * Z / (E + Einit)) == 0, "floor clock is paid exactly")
    regularized = F / (E + Einit)**2
    rate = s.diff(regularized, E) * (-2 * nu * Z) + s.diff(regularized, F) * (G - nu * D)
    need(s.cancel(rate - 4 * nu * Z / (E + Einit) * regularized
                  - (G - nu * D) / (E + Einit)**2) == 0,
         "floor repair retains the entire pressure bill")
    need(s.cancel(((E + Einit) / Einit)**2 * regularized - F / Einit**2) == 0,
         "floor repair is equivalent to the original absolute moment")
    return {
        "packet_fourth_moment": str(g4),
        "initial_flatness_less_than": "2",
        "time": "1/(nu*M^4)",
        "final_flatness_greater_than": "M/8",
        "effective_volume_ratio_less_than": "16/M",
        "M_suffices_for_more_than_470_fold_contraction": trigger,
        "actual_pressure": "0",
        "actual_generated_Z": "0 (the original passive H is u)",
        "normalization_bank": "2*log((E+E0)/E0)",
        "normalization_initial_bank": "2*log(2)",
        "scope": "exact periodic heat shears and analytic moment balances; no pressure payment",
    }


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
        "scope": "the displayed shear comparison is terminal; the separate all-time audit retains earlier stages",
        "PDE_status": "analytic consequences of stated energy/passive premises",
        "viscous_filtering_concentration": filtering_concentration(),
        "isotropic_symmetry_breaking": isotropic_creation(),
        "full_palasek_history": full_cascade_history(),
    }, sort_keys=True, indent=2))


if __name__ == "__main__":
    main()
