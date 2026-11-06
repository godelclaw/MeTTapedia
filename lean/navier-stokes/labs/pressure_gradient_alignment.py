"""Affine pressure-gradient alignment and actual NS tangent checks.

CLMS, affine BMO composition, localization and the PDE transfer are analytic
arguments in README.md. These exact algebraic checks do not certify those
estimates in Lean or supply alignment along arbitrary fluid histories.
"""
import hashlib
import json
from fractions import Fraction as Q
from pathlib import Path

import sympy as s
import pressure_speed_jacobian as j

q, f = j.q, j.f


def need(ok, message):
    if not bool(ok):
        raise ArithmeticError(message)


def affine_and_cutoffs():
    d = s.symbols('d', positive=True)
    a, b = s.Matrix(s.symbols('a0:3')), s.Matrix(s.symbols('b0:3'))
    matrix = s.diag(d, 1, 1)
    cofactor = matrix.det()*matrix.inv()
    need(all(s.expand(z) == 0 for z in
             (matrix*a).cross(matrix*b)-cofactor*a.cross(b)),
         'anisotropic gradients transform with the full cofactor')
    need(d*cofactor.inv() == matrix,
         'volume and inverse-cofactor factors cancel in the dual pairing')
    normalized = matrix/d**s.Rational(1, 3)
    need(s.simplify(normalized.det()) == 1,
         'the affine BMO theorem is applied to a measure-preserving map')
    theta, p, e = s.symbols('theta p e', real=True)
    h = s.Matrix(s.symbols('h0:3'))
    chis = (s.cos(theta), s.sin(theta))
    dchis = (-s.sin(theta), s.cos(theta))
    localized = s.zeros(3, 1)
    for c, dc in zip(chis, dchis):
        localized += (c*a+p*dc*h).cross(c*b+e*dc*h)
    need(all(s.trigsimp(z) == 0 for z in localized-a.cross(b)),
         'one shared quadratic partition reconstructs the exact Jacobian')
    need(s.trigsimp(chis[0]**2-chis[1]**2) != 1,
         'independent signed cutoff choices need not reconstruct it')
    return dict(cofactor=list(map(str, cofactor.diagonal())),
                dual_matrix=list(map(str, matrix.diagonal())),
                joint_partition=True,
                analytic_input='CLMS and logarithmic affine BMO composition, not checked by finite algebra')


def powers():
    # Every exponent is relative to r=F/Fstar; datum factors remain fixed.
    d_power, d_log = -Q(1, 6), -1
    k_power, k_log = Q(1, 6), -Q(1, 2)
    need(Q(1, 6)+d_power == 0 and 1+d_log == 0,
         'the coherent principal term has a datum-fixed diffusion coefficient')
    young_power = Q(4, 3)+2*k_power
    boundary_power = Q(7, 6)+2*k_power-d_power
    need(young_power == boundary_power == Q(5, 3),
         'both localization prices have the PG exponent, not a worse power')
    need(2*k_log+2 == 2*k_log-d_log+1 == 1,
         'both localization prices retain exactly one logarithm')
    need(d_power+k_power == 0 and d_log+k_log == -Q(3, 2),
         'constructing patches from a direction Lipschitz bound has a real cost')
    x, nu, a = s.symbols('x nu a', positive=True)
    need(s.expand(nu*x*x/8+2*a*a/nu-a*x-
                  (s.sqrt(nu/8)*x-s.sqrt(2/nu)*a)**2) == 0,
         'the boundary cross term retains its Young remainder')
    return dict(delta='delta0*r^(-1/6)/(1+log r)',
                patch_gradient='K0*r^(1/6)/(1+log r)^(1/2)',
                both_lower_order_powers=str(young_power),
                naive_direction_rate='at most a fixed multiple of (1+log r)^(-3/2)',
                supply='OPEN for arbitrary actual original-remainder histories')


def base_field():
    return [q.mode((0, 1, 0), 1, True), q.mode((1, 0, 0), 1, True),
            f.add(q.mode((1, 0, 0), 1, True), q.mode((1, 1, 0), 1, True))]


def actual_tangents():
    v = base_field()
    e, p0 = f.dot(v, v), f.scale(2, q.pressure(v))
    ex, ey = f.diff(e, 0), f.diff(e, 1)
    n = s.symbols('n', positive=True)
    c = n/(n*n+1)
    need(q.mean(e) == 2 and q.pair(e, e) == Q(23, 4),
         'energy and quartic norms do not depend on the integer frequency')
    need(q.pair(ex, ex) == Q(9, 2) and q.pair(ey, ey) == 2,
         'both speed-gradient components are retained')
    dterms = []
    for k in (0, 1):
        derivatives = [f.diff(a, k) for a in v]
        dterms.append(4*q.pair(e, f.dot(derivatives, derivatives))+
                      2*q.pair(f.diff(e, k), f.diff(e, k)))
    need(dterms == [Q(37, 2), Q(11)], 'the entire quartic dissipation is counted')
    gx, gy = 4*q.pair(f.mul(p0, v[0]), ex), 4*q.pair(f.mul(p0, v[1]), ey)
    need((gx, gy) == (0, 1), 'the signed pressure work is positive and nonzero')
    den = s.Rational(9, 2)*n*n+2

    def angle_rate(et_parts, coefficients):
        rx = sum(s.Rational(2*q.pair(ex, f.diff(et, 0)))*a
                 for et, a in zip(et_parts, coefficients))
        ry = sum(s.Rational(2*q.pair(ey, f.diff(et, 1)))*a
                 for et, a in zip(et_parts, coefficients))
        return s.factor((ry*den-2*(n*n*rx+ry))/den**2)

    et_N = [f.scale(-1, f.mul(v[0], ex)),
            f.scale(-1, f.mul(v[1], ey)),
            f.scale(-2, f.mul(v[0], f.diff(p0, 0))),
            f.scale(-2, f.mul(v[1], f.diff(p0, 1)))]
    nonlinear_rate = angle_rate(et_N, (n, 1, n*c, c))
    et_H = [f.scale(2, f.dot(v, [f.diff(f.diff(a, k), k) for a in v]))
            for k in (0, 1)]
    heat_rate = angle_rate(et_H, (n*n, 1))
    need(s.factor(heat_rate-12*n*n*(3*n*n-5)/(9*n*n+4)**2) == 0,
         'the unit-viscosity angle production has an exact whole-family formula')
    records = []
    for N in (1, 2, 4, 8):
        u = [{(N*k[0], k[1], k[2]): z for k, z in row.items()} for row in v]
        q.physical(u)
        p, speed = q.pressure(u), f.dot(u, u)
        wanted = {(N*k[0], k[1], k[2]): z*Q(N, N*N+1) for k, z in p0.items()}
        f.equal(p, wanted, 'the actual full canonical pressure solves the anisotropic Poisson equation')
        g, h = f.grad(p), f.grad(speed)
        gp, hp = j.norm2(g[1:])/j.norm2(g), j.norm2(h[1:])/j.norm2(h)
        need(gp == Q(1, N*N+1) and hp == Q(4, 9*N*N+4) and hp <= gp,
             'one common physical axis controls both actual gradients')
        Nactual = q.source(u, p)
        Hactual = [f.lap(a) for a in u]
        rates = []
        for tangent in (Nactual, Hactual):
            ht = f.grad(f.scale(2, f.dot(u, tangent)))
            rates.append((2*j.inner(h[1:], ht[1:])*j.norm2(h)-
                          j.norm2(h[1:])*2*j.inner(h, ht))/j.norm2(h)**2)
        need(s.Rational(rates[0]) == nonlinear_rate.subs(n, N) and
             s.Rational(rates[1]) == heat_rate.subs(n, N),
             'direct complete NS tangents match the independent scaled-coordinate calculation')
        G = 4*sum(q.pair(f.mul(p, a), f.diff(speed, k)) for k, a in enumerate(u))
        need(G == Q(N, N*N+1), 'this alignment does not mean zero or negative pressure work')
        if N >= 2:
            need(rates[1] > 0, 'viscosity can increase the squared speed-gradient cone ratio')
        if N >= 4:
            need(sum(rates) > 0,
                 'the full actual positive-viscosity flow initially worsens that ratio')
        records.append(dict(N=N, G=str(G), pressure_cone_squared=str(gp),
                            speed_cone_squared=str(hp),
                            speed_cone_Euler_rate=str(rates[0]),
                            speed_cone_unit_heat_rate=str(rates[1])))
    N, amplitude = 100, 100**4
    ratio = Q(2*amplitude*N, (N*N+1)*(37*N*N+22))
    need(ratio > 1, 'small gradient cones alone do not imply a viscosity-paid actual initial burst')
    uA = [{(N*k[0], k[1], k[2]): amplitude*z for k, z in row.items()}
          for row in v]
    q.physical(uA)
    pA, eA = q.pressure(uA), f.dot(uA, uA)
    full_tangent = q.vector_add(q.source(uA, pA), [f.lap(a) for a in uA])
    rate = 4*j.inner([f.mul(eA, a) for a in uA], full_tangent)
    expected_rate = Q(amplitude**5*N, N*N+1)-Q(amplitude**4*(37*N*N+22), 2)
    need(rate == expected_rate and rate > 0,
         'the positive burst is independently checked using the entire actual NS tangent')
    return dict(E='2*a^2', F='23*a^4/4', G='a^5*N/(N^2+1)',
                D4='a^4*(37*N^2+22)/2',
                positive_viscosity_burst=dict(N=N, amplitude=amplitude, nu=1,
                                             pressure_over_dissipation=str(ratio)),
                speed_cone_nonlinear_rate=str(nonlinear_rate),
                speed_cone_unit_heat_rate=str(heat_rate), cases=records,
                scope='smooth 2D3C actual unforced local histories at all finite amplitudes; not reached original Z or a singularity',
                dynamic_alignment='not proved by the static estimate or the initial cone')


def main():
    result = dict(affine=affine_and_cutoffs(), powers=powers(),
                  physical=actual_tangents(),
                  certification='exact algebra only; Hardy estimates and actual local PDE transfer remain analytic')
    result['source_sha256'] = hashlib.sha256(Path(__file__).read_bytes()).hexdigest()
    print(json.dumps(result, sort_keys=True, indent=2))


if __name__ == '__main__':
    main()
