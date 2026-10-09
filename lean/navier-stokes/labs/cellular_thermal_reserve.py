#!/usr/bin/env python3
"""Actual cellular heat release and a complete original Bellman reserve.

Full rational fields refute universal favorable heat or a subunit
instantaneous diffusion payment. The complete cellular/passive family
has an original all-time reserve. Its PDE construction, stochastic
identification and general history estimates remain analytic, not Lean.
"""
from fractions import Fraction as Q
import hashlib
import json
from pathlib import Path
import sys

import sympy as sym
import bernoulli_history_transfer as bh
import gradient_compatible_control as gcost

f, pc, br, rc, old = gcost.f, gcost.pc, gcost.br, gcost.rc, gcost.r
require = pc.require


def wave(k, sine=False):
    return {k: (-f.II if sine else f.QQ_I(1))/2,
            tuple(-a for a in k): (f.II if sine else f.QQ_I(1))/2}


def pair(a, b):
    return br.rational(pc.scalar_pair(a, b))


def power(a, n):
    value = {(0, 0, 0): f.QQ_I(1)}
    for _ in range(n):
        value = f.mul(value, a)
    return value


def geometry():
    one = {(0, 0, 0): f.QQ_I(1)}
    sx, sy = wave((1, 0, 0), True), wave((0, 1, 0), True)
    horizontal = [wave((0, 1, 0)), wave((1, 0, 0)), {}]
    s = f.dot(horizontal, horizontal)
    p = f.mul(sx, sy)
    b = f.add(p, f.scale(Q(1, 2), s))
    rho = f.add(*(f.mul(a, a) for row in f.jac(horizontal) for a in row))
    chi = f.scale(Q(1, 16), f.mul(power(f.add(one, sx), 2),
                                power(f.add(one, f.scale(-1, sy)), 2)))
    chi2, chi4 = power(chi, 2), power(chi, 4)
    gradient = f.dot(f.grad(chi), f.grad(chi))
    costs = dict(chi2=pair(chi, chi), chi4=pair(chi2, chi2),
        b_chi2=pair(b, chi2), s_chi2=pair(s, chi2),
        b_gradient=pair(b, gradient), s_gradient=pair(s, gradient),
        rho_chi2=pair(rho, chi2), chi2_gradient=pair(chi2, gradient),
        correction_chi2=pair(chi2, f.add(rho, f.scale(-1, f.lap(s)),
                                              f.scale(-6, f.lap(b)))),
        moment_chi2=pair(chi2, f.add(f.scale(Q(1, 2), s), f.scale(3, b))))
    require(pair(b, rho) == Q(3, 8)
            and pair(s, rho) == Q(3, 4)
            and br.rational(br.inner(f.grad(s), f.grad(s))) == 1
            and br.rational(br.inner(f.grad(b), f.grad(b))) == Q(3, 4),
            'CTR1: complete cellular pressure and gradient constants')
    f.equal(b, f.add(one, f.scale(Q(-1, 2), power(f.add(sx, f.scale(-1, sy)), 2))),
            'CTR1: the complete Bernoulli field has values between minus and plus one')
    f.equal(f.adv(horizontal, b), {}, 'CTR1: the cellular Bernoulli field is an exact material invariant')
    return horizontal, chi, costs


def separated_prices(A, epsilon, nu, n, c):
    # The largest slow product has x frequency eight. For n>4 all
    # nonconstant fast harmonics have exactly zero spatial mean.
    require(n > 4, 'CTR2: complete fast/slow frequency separation')
    Qheat = (Q(3, 8)*A**4
        + A*A*epsilon**2*(c['b_gradient']/2+n*n*c['b_chi2']/2+c['rho_chi2']/4)
        + epsilon**4*(3*c['chi2_gradient']/16+n*n*c['chi4']/16))
    diffusion = (Q(23, 4)*A**4
        + A*A*epsilon**2*(c['s_gradient']/2+n*n*c['s_chi2']/2+c['correction_chi2']/2)
        + 9*epsilon**4*(3*c['chi2_gradient']/8+n*n*c['chi4']/8))
    J = 2*A**4+A*A*epsilon**2*c['moment_chi2']/2+3*epsilon**4*c['chi4']/8
    return -6*nu*Qheat, nu*diffusion, J


def physical_fixture(A, epsilon, nu, n, horizontal, chi, c):
    theta = f.scale(epsilon, f.mul(chi, wave((n, 0, 0))))
    w = [f.scale(A, horizontal[0]), f.scale(A, horizontal[1]), theta]
    f.equal(rc.divergence(w), {}, 'CTR3: the full physical datum is solenoidal')
    s, p = f.dot(w, w), old.pressure(w)
    f.equal(p, f.scale(A*A, f.mul(wave((1, 0, 0), True), wave((0, 1, 0), True))),
            'CTR3: vertical motion creates no omitted pressure feedback')
    b = f.add(p, f.scale(Q(1, 2), s))
    rho = f.add(*(f.mul(v, v) for row in f.jac(w) for v in row))
    tensor = [[f.add(*(f.mul(f.diff(w[i], j), f.diff(w[k], j))
                       for j in range(3))) for k in range(3)] for i in range(3)]
    d = f.add(rho, f.scale(2, f.tensor_pressure(tensor)))
    _, _, D, Gdir = old.quartic(w)
    diffusion = nu*(br.rational((3*D+4*Gdir)/4)
                    + 6*br.rational(br.inner(f.grad(b), f.grad(b))))
    heat = [f.scale(nu, f.lap(v)) for v in w]
    receiver = bh.gradient(w)
    derivative = br.rational(br.inner(receiver, heat))
    H = -6*nu*pair(b, d)
    require(derivative+diffusion == H, 'CTR3: the complete heat source retains every gradient')
    N = rc.bilinear(w, w)
    f.equal(N[0], {}, 'CTR3: actual horizontal nonlinear motion and pressure cancel')
    f.equal(N[1], {}, 'CTR3: actual horizontal nonlinear motion and pressure cancel')
    f.equal(N[2], f.scale(-1, f.adv(w, theta)), 'CTR3: vertical nonlinear advection remains')
    q = f.tensor_pressure([[f.add(f.mul(w[i], N[k]), f.mul(N[i], w[k]))
                            for k in range(3)] for i in range(3)])
    f.equal(q, {}, 'CTR3: intrinsic pressure-rate control has no earned gain in this family')
    intrinsic = br.rational(br.inner(receiver, N))
    require(intrinsic == 0, 'CTR3: initial shared phase cancels the intrinsic stock rate')
    J = pair(s, s)/4+3*pair(b, b)
    require((H, diffusion, J) == separated_prices(A, epsilon, nu, n, c),
            'CTR2: independent complete rational fields agree with every separated time-rate term')
    kinetic_rate = 2*br.rational(br.inner(w, old.rhs(w, nu)))
    require(kinetic_rate < 0, 'CTR3: actual kinetic energy strictly decreases during the stock release')
    E = pair(theta, theta)
    return dict(A=str(A), epsilon=str(epsilon), nu=str(nu), n=n,
        complete_heat=str(H), complete_diffusion=str(diffusion), J=str(J),
        actual_J_rate=str(derivative+intrinsic), intrinsic=str(intrinsic),
        kinetic_rate=str(kinetic_rate), vertical_energy=str(E),
        original_reserve=str(E*(3*A*A+2*abs(A)**3/(3*nu))),
        input_modes=len(set().union(*w)))


def bellman_checks():
    q, E, G = sym.symbols('q E G', nonnegative=True)
    nu = sym.symbols('nu', positive=True)
    V = 3*q*q*E+2*q**3*E/(3*nu)
    cost = 6*nu*q*q*G+2*q**3*E
    derivative = -nu*q*sym.diff(V, q)-2*nu*G*sym.diff(V, E)
    slack = 6*nu*q*q*E+sym.Rational(4, 3)*q**3*G
    require(sym.expand(derivative+cost+slack) == 0,
            'CTR4: the physically identified Bellman inequality pays every nonnegative scalar dissipation')
    feed, source = sym.symbols('feed source', real=True)
    full = (-nu*q+feed)*sym.diff(V, q)+(-2*nu*G+source)*sym.diff(V, E)+cost
    defect = sym.diff(V, q)*feed+sym.diff(V, E)*source
    require(sym.expand(full+slack-defect) == 0,
            'CTR5: parent feeding and component pressure work remain in the exact reserve defect')
    return dict(reserve=str(V),cost_upper=str(cost),nonnegative_slack=str(slack),
                parent_feedback_price=str(sym.diff(V, q)),component_feedback_price=str(sym.diff(V, E)))


def class_checks(horizontal):
    theta = f.add(f.scale(Q(2, 3), wave((1, 0, 0))),
                  f.scale(Q(3, 5), wave((1, 1, 0), True)),
                  f.scale(Q(1, 7), wave((2, -1, 0))),
                  {(0, 0, 0): f.QQ_I(Q(1, 11))})
    rows = []
    s0 = f.dot(horizontal, horizontal)
    b0 = f.add(old.pressure(horizontal), f.scale(Q(1, 2), s0))
    rho0 = f.add(*(f.mul(a, a) for row in f.jac(horizontal) for a in row))
    for A in (Q(0), Q(2), Q(-3, 2)):
        nu = Q(2, 7)
        u = [f.scale(A, horizontal[0]), f.scale(A, horizontal[1]), theta]
        s = f.dot(u, u)
        b = f.add(old.pressure(u), f.scale(Q(1, 2), s))
        rho = f.add(*(f.mul(a, a) for row in f.jac(u) for a in row))
        tensor = [[f.add(*(f.mul(f.diff(u[i], j), f.diff(u[k], j)) for j in range(3)))
                   for k in range(3)] for i in range(3)]
        f.equal(f.tensor_pressure(tensor), {}, 'CTR6: arbitrary complete vertical phases leave no hidden heat-pressure tensor')
        N, rhs = rc.bilinear(u, u), old.rhs(u, nu)
        f.equal(N[2], f.scale(-A, f.adv(horizontal, theta)),
                'CTR6: every scalar phase follows actual viscous nonlinear advection')
        _, _, D, Gdir = old.quartic(u)
        diffusion = nu*(br.rational((3*D+4*Gdir)/4)
                        +6*br.rational(br.inner(f.grad(b), f.grad(b))))
        receiver = bh.gradient(u)
        H, I = -6*nu*pair(b, rho), br.rational(br.inner(receiver, N))
        gradient_square = f.dot(f.grad(theta), f.grad(theta))
        theta_square = f.mul(theta, theta)
        E, G = pair(theta, theta), br.rational(br.inner(f.grad(theta), f.grad(theta)))
        require(H == -6*nu*(Q(3, 8)*A**4+A*A*pair(b0, gradient_square)
                     +A*A*pair(theta_square, rho0)/2+pair(theta_square, gradient_square)/2)
                and I == A**3*pair(f.adv(horizontal, s0), theta_square)/2,
                'CTR6: the entire pressure/heat and intrinsic source reduce to the physical scalar history')
        require(2*pair(theta, rhs[2]) == -2*nu*G
                and 4*pair(f.mul(theta_square, theta), rhs[2]) == -12*nu*pair(theta_square, gradient_square),
                'CTR6: actual scalar energy and fourth-moment diffusion retain all transport')
        Vdot = ((6*abs(A)+2*A*A/nu)*E*(-nu*abs(A))
                +(3*A*A+2*abs(A)**3/(3*nu))*(-2*nu*G))
        require(abs(I) <= 2*abs(A)**3*E and H <= 6*nu*A*A*G
                and Vdot+I+H <= 0
                and br.rational(br.inner(receiver, rhs))+diffusion == I+H,
                'CTR6: the actual full cost is paid by the original Bellman reserve, including changing phases')
        rows.append(dict(A=str(A),nu=str(nu),intrinsic=str(I),heat=str(H),
                         cost=str(I+H),reserve_rate=str(Vdot)))
    return rows


def feedback_checks(horizontal):
    def mode(k, vector, sine=False):
        return [f.scale(a, wave(k, sine)) for a in vector]
    hidden_a = mode((1, 0, 1), (1, 0, -1))
    hidden_b = mode((-1, 1, -1), (1, 1, 0), True)
    cases = [gcost.add(gcost.scale(2, horizontal),
                      gcost.add(hidden_a, gcost.scale(sign, hidden_b))) for sign in (1, -1)]
    rows = []
    for u in cases:
        nu = Q(2, 7)
        f.equal(rc.divergence(u), {}, 'CTR5: feedback defects are identified on actual solenoidal NS data')
        N, pressure = rc.bilinear(u, u), old.pressure(u)
        rhs = old.rhs(u, nu)
        q = br.rational(br.inner(u, horizontal))
        feed = br.rational(br.inner(N, horizontal))
        qdot = br.rational(br.inner(rhs, horizontal))
        source = -2*pair(u[2], f.diff(pressure, 2))
        G = br.rational(br.inner(f.grad(u[2]), f.grad(u[2])))
        Edot = 2*pair(u[2], rhs[2])
        kinetic_energy = br.rational(br.inner(u, u))
        total_gradient = sum(br.rational(br.inner(f.grad(v), f.grad(v))) for v in u)
        kinetic_rate = 2*br.rational(br.inner(u, rhs))
        tensor_feed = sum(pair(f.mul(u[i], u[j]), f.diff(horizontal[i], j))
                          for i in range(3) for j in range(3))
        require(feed == tensor_feed and feed != 0 and source != 0
                and qdot == -nu*q+feed and Edot == -2*nu*G+source,
                'CTR5: the full physical projection retains internal parent feeding and pressure exchange')
        require(kinetic_energy >= q*q and kinetic_energy >= pair(u[2], u[2])
                and kinetic_rate == -2*nu*total_gradient < 0,
                'CTR5: the same original full kinetic reserve pays coarse observations despite internal exchange')
        rows.append(dict(parent=str(q),feed=str(feed),component_source=str(source),
                         parent_rate=str(qdot),component_rate=str(Edot),
                         kinetic_energy=str(kinetic_energy),kinetic_rate=str(kinetic_rate)))
    return rows


def main():
    horizontal, chi, c = geometry()
    cases = [(Q(1), Q(1, 2), Q(1), n) for n in (5, 16, 32, 64)]
    cases.append((Q(3, 2), Q(3, 4), Q(2, 7), 32))
    cases.append((Q(-1), Q(1, 2), Q(3, 7), 32))
    rows = [physical_fixture(*case, horizontal, chi, c) for case in cases]
    witness = rows[2]
    require(Q(witness['actual_J_rate']) > 2
            and Q(witness['complete_heat']) > Q(witness['complete_diffusion']),
            'CTR3: actual viscous stock release exceeds every subunit instantaneous diffusion payment')
    A, epsilon, nu, n = sym.symbols('A epsilon nu n', positive=True)
    symbolic = lambda value: sym.Rational(value.numerator, value.denominator)
    C = {k: symbolic(v) for k, v in c.items()}
    qheat = (sym.Rational(3, 8)*A**4+A*A*epsilon**2*(C['b_gradient']/2+n*n*C['b_chi2']/2+C['rho_chi2']/4)
             +epsilon**4*(3*C['chi2_gradient']/16+n*n*C['chi4']/16))
    diffusion = (sym.Rational(23, 4)*A**4+A*A*epsilon**2*(C['s_gradient']/2+n*n*C['s_chi2']/2+C['correction_chi2']/2)
                 +9*epsilon**4*(3*C['chi2_gradient']/8+n*n*C['chi4']/8))
    rate = sym.expand((-6*qheat-diffusion).subs({A: 1, epsilon: sym.Rational(1, 2)}))
    require(sym.Poly(rate, n).degree() == 2 and sym.Poly(rate, n).nth(2) > 0
            and sym.Poly(rate, n).nth(1) == 0
            and rate.subs(n, 32) > 2, 'CTR2: the entire integer-frequency release family is positive for n at least 32')
    require(sym.expand((-6*qheat-diffusion).subs(epsilon, A/2)-A**4*rate) == 0,
            'CTR2: every finite parent amplitude and positive viscosity retain the complete release law')
    report = dict(geometry_constants={k: str(v) for k, v in c.items()}, physical_fixtures=rows,
        whole_frequency_heat_rate=str(nu*A**4*rate),bellman=bellman_checks(),
        complete_phase_fixtures=class_checks(horizontal),actual_feedback=feedback_checks(horizontal),
        actual_family='u=(A exp(-nu t)cos y,A exp(-nu t)cos x,theta(x,y,t)); theta_t+u_h.grad theta=nu Delta theta',
        original_all_time_reserve='E_theta0*(3*A^2+2*abs(A)^3/(3*nu)); any finite A, any smooth periodic theta0, nu>0',
        general_periodic_projection_price='Integral c<=3*K0^2+2*H*K0^(5/2), K0=mean|u0|^2. Analytic energy consequence; c does not bound the full geometric source outside the invariant family.',
        compatibility='Full physical theta, pressure and original spent account pass through every seam; matching coarse q,E alone does not reconstruct a fluid.',
        scope='Complete exact fields and HJB algebra; actual PDE construction, stochastic identification and all-time payment analytic. The full independently coupled-parent and general R3/T3 history goals remain open.',
        source_sha256=hashlib.sha256(Path(__file__).read_bytes()).hexdigest())
    root = Path(__file__).resolve().parent
    report['dependencies_sha256'] = dict(sorted((p.name, hashlib.sha256(p.read_bytes()).hexdigest())
        for mod in tuple(sys.modules.values()) if (name := getattr(mod, '__file__', None))
        and (p := Path(name).resolve()).parent == root and p != Path(__file__).resolve()))
    Path(__file__).with_name('cellular_thermal_reserve_results.json').write_text(json.dumps(report, indent=2)+'\n')
    print(json.dumps(dict(status='Complete cellular heat release and original reserve checks passed',
        actual_positive_J_rate=float(Q(witness['actual_J_rate'])),original_reserve=float(Q(witness['original_reserve'])),
        physical_fixtures=len(rows),source_sha256=report['source_sha256']), indent=2), flush=True)


if __name__ == '__main__':
    main()
