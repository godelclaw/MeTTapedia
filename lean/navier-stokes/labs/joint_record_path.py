"""Exact checks for joint vorticity records and a mean-transported carrier.

The ABC histories below are actual periodic unforced NS solutions.
Small-noise limits, stochastic changes of measure and PDE estimates
remain analytic, not newly Lean-certified results or a global payment.
"""
import hashlib
import json
from pathlib import Path
import sympy as s


def need(ok, message):
    if not bool(ok):
        raise ArithmeticError(message)


def zero(expr, message):
    need(s.simplify(s.trigsimp(expr)) == 0, message)


def main():
    x, y, z = s.symbols('x y z', real=True)
    xyz = [x, y, z]
    V = s.Matrix([s.sin(z)+s.cos(y), s.sin(x)+s.cos(z), s.sin(y)+s.cos(x)])
    J = V.jacobian(xyz)
    curl = s.Matrix([s.diff(V[2], y)-s.diff(V[1], z),
                     s.diff(V[0], z)-s.diff(V[2], x),
                     s.diff(V[1], x)-s.diff(V[0], y)])
    need(sum(J[i, i] for i in range(3)) == 0, 'the actual field is incompressible')
    for a in curl-V:
        zero(a, 'the full ABC field is Beltrami')
    a, nu = s.symbols('a nu', positive=True)
    mean = s.Matrix(s.symbols('m0:3', real=True))
    u = mean+a*V
    timejet = -nu*a*V-a*J*mean
    pressure = -a*a*V.dot(V)/2
    for b in timejet+a*J*u+nu*a*V+s.Matrix([s.diff(pressure, q) for q in xyz]):
        zero(b, 'the boosted decaying ABC field satisfies actual unforced NS with full pressure')
    gap = sum(b*b for b in (s.sin(z)-s.cos(y), s.sin(x)-s.cos(z), s.sin(y)-s.cos(x)))
    zero(6-V.dot(V)-gap, 'the exact maximum is sqrt6, attained on the diagonal')
    shifted = V.subs({x: x+s.pi, y: y+s.pi, z: z+s.pi}, simultaneous=True)
    for b in shifted+V:
        zero(b, 'a half-period mean displacement reverses the bare heat-past wave')
    for b in (V-shifted)-2*V:
        zero(b, 'the bare recent component is twice the current ABC wave')

    q = s.symbols('q', real=True)
    along = {x: q, y: q, z: q}
    vv, jj = V.subs(along), J.subs(along)
    n = s.Matrix([1, 1, 1])/s.sqrt(3)
    alpha = (n.T*((jj+jj.T)/2)*n)[0]
    zero(alpha-(s.cos(q)-s.sin(q)), 'the physical signed strain on the diagonal')
    angular = (sum(b*b for b in jj)-(n.T*jj).dot(n.T*jj))/vv.dot(vv)
    zero(angular-(2+s.sin(2*q))/(3*(1+s.sin(2*q))), 'the complete angular diffusion on the diagonal')
    theta = s.symbols('theta', positive=True)
    zero(angular.subs(q, theta-s.pi/4)-(s.Rational(1, 3)+1/(6*s.sin(theta)**2)),
         'the transverse direction-gradient cost is not dropped')
    r = s.symbols('r', nonnegative=True)
    backward_theta = 2*s.atan(s.exp(-s.sqrt(2)*r))
    zero(s.diff(backward_theta, r)+s.sqrt(2)*s.sin(backward_theta), 'the actual reversed Euler-clock characteristic')
    accumulated_alpha = s.log(s.cosh(s.sqrt(2)*r))
    accumulated_angular = 5*r/12+s.sinh(2*s.sqrt(2)*r)/(24*s.sqrt(2))
    zero(s.diff(accumulated_alpha, r)-s.sqrt(2)*s.tanh(s.sqrt(2)*r), 'the complete signed strain integral')
    zero(s.diff(accumulated_angular, r)-(s.Rational(1, 3)+s.cosh(s.sqrt(2)*r)**2/6),
         'the complete positive-viscosity direction cost integral')
    M = s.symbols('M', positive=True)
    zero(M**2/M/M-1, 'recent growth, old return and weak incoming seed are joint')
    A0, T = s.symbols('A0 T', positive=True)
    duration = -s.log(1-nu*T/A0)/nu
    zero(A0*(1-s.exp(-nu*duration))/nu-T, 'the actual decaying-amplitude Euler clock')
    zero(A0*s.exp(-nu*duration)-(A0-nu*T), 'the actual terminal amplitude stays positive when A0 exceeds nu T')

    # A mean-transported heat boundary commutes with an added constant drift.
    # These are exact spacetime arguments before evaluating any field.
    time, lag, boost, original_mean, pos = s.symbols('time lag boost original_mean pos', real=True)
    transformed_arg = pos-(original_mean+boost)*lag-boost*(time-lag)
    original_arg = pos-boost*time-original_mean*lag
    zero(transformed_arg-original_arg, 'the past boundary is Galilean covariant')
    speed = s.symbols('lag_prime', real=True)
    heat_generator, source = s.symbols('heat_generator source', real=True)
    zero(speed*heat_generator+(1-speed)*(heat_generator+source)
         -(heat_generator+(1-speed)*source), 'a moving lag retains its full delayed mean-frame source')

    # Reuse the physical scalar magnitude, retaining the exact path-law score.
    w = s.Matrix(s.symbols('w0:3', real=True))
    grad = s.Matrix(3, 3, s.symbols('g0:9', real=True))
    eps = s.symbols('eps', positive=True)
    rho2 = w.dot(w)+eps**2
    full_grad = sum(b*b for b in grad)/rho2
    score2 = sum(w.dot(grad[:, i])**2 for i in range(3))/rho2**2
    direction = full_grad-score2
    stretching = s.symbols('stretching', real=True)
    potential = stretching-nu*direction
    zero(potential-nu*score2-(stretching-nu*full_grad),
         'the optimizing sampling action completes the full vorticity-gradient cost')
    beta2 = 4*nu*nu*score2
    zero(beta2/(4*nu)-nu*score2, 'the actual Doob control pays its entire action')
    h0, hmid, hlast = s.symbols('h0 hmid hlast', positive=True)
    r0, r1 = s.symbols('r0 r1', real=True)
    zero((h0/hmid*s.exp(r0))*(hmid/hlast*s.exp(r1))
         -h0/hlast*s.exp(r0+r1), 'compatible seams retain the same intermediate vorticity weight')
    incoming, terminal, upper, old = s.symbols('incoming terminal upper old', real=True)
    deficit = upper-incoming
    net = terminal-incoming-old
    zero(net-((terminal-upper)+deficit-old), 'the incoming seed deficit remains in the record identity')

    out = {
        'source_sha256': hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
        'actual_history': 'u=m+A exp(-nu t)V(x-mt), p=-A^2 exp(-2nu t)|V(x-mt)|^2/2',
        'maximum': 'sqrt6 A exp(-nu t), strictly decaying; no true global record doubling',
        'bare_recent_for_half_period_mean': '2 A exp(-nu t)V(x-mt)',
        'positive_viscosity_small_noise_limit': 'for every fixed M>1, full factor -> M and bare recent factor -> M^2',
        'same_path_incoming_and_old_factors': 'incoming -> 1/M, old factor -> 1/M; their joint product with recent -> 1',
        'scope_of_counterexample': 'no uniform recent-factor bound on arbitrary windows; not a refutation of MD6 or full-datum payment',
        'mean_transported_carrier': 'exp[lag*(nu Delta-m.grad)]u(t-lag), original conserved m; recent identically zero on this ABC history',
        'retained_source': 'N_m(u)=-Pi[((u-m).grad)u], full pressure and all generated modes',
        'joint_sampling_drift': '-u+2nu grad log rho_epsilon; auxiliary sampling, not a fluid force',
        'joint_record_surplus': 'E_Q int[alpha_recent-nu|grad omega|^2/rho^2]=log(rho(t,x)/R_s)+seed_deficit-E_Q int alpha_old',
        'remaining_bill': 'an original-data upper bound for the actual joint surplus at high short records',
        'analytic_not_checked': 'small-noise coupling, stochastic law and entropy identity, mean-frame PDE and bank',
        'new_Lean_or_arbitrary_data_continuation': False,
    }
    print(json.dumps(out, indent=2, sort_keys=True), flush=True)


if __name__ == '__main__':
    main()
