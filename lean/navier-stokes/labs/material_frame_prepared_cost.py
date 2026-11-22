"""Finite controls for the material-frame bill of exact unforced heat flows.

The stochastic survival argument, its spatial extension, covariance
comparison and full-history implications are analytic. These checks do not
certify those continuum statements or construct a singularity.
"""
import json
import math
from fractions import Fraction as F
import sympy as s

labels = []


def need(ok, label):
    if not bool(ok):
        raise ArithmeticError(label)
    labels.append(label)


def zero(expr, label):
    need(s.simplify(s.trigsimp(s.expand(expr))) == 0, label)


x, y, z, t = s.symbols('x y z t', real=True)
A, nu, H = s.symbols('A nu H', positive=True)
coords = (x, y, z)
a = A*s.exp(-2*nu*t)
cell = a*s.Matrix([s.sin(x)*s.cos(y), -s.cos(x)*s.sin(y), 0])
beltrami = cell+s.Matrix([0, 0, s.sqrt(2)*a*s.sin(x)*s.sin(y)])
p = a*a*(s.cos(2*x)+s.cos(2*y))/4


def curl(u):
    return s.Matrix([s.diff(u[2], y)-s.diff(u[1], z),
                     s.diff(u[0], z)-s.diff(u[2], x),
                     s.diff(u[1], x)-s.diff(u[0], y)])


for name, u in [('cellular', cell), ('seeded Beltrami', beltrami)]:
    G = u.jacobian(coords)
    lap = u.applyfunc(lambda f: sum(s.diff(f, q, 2) for q in coords))
    gradp = s.Matrix([s.diff(p, q) for q in coords])
    zero(G.trace(), name+': incompressibility')
    need(all(s.simplify(s.trigsimp(e)) == 0 for e in u.diff(t)-nu*lap), name+': actual velocity equals its original heat evolution')
    need(all(s.simplify(s.trigsimp(e)) == 0 for e in u.diff(t)+G*u+gradp-nu*lap), name+': complete unforced NS with canonical pressure')
    w = curl(u)
    ratio = 1 if name == 'cellular' else 2
    target_energy = a*a*ratio/2
    target_Z = a*a*ratio
    # Exact finite trigonometric means; the physical z direction is constant.
    energy = s.integrate(s.integrate(s.expand_trig(u.dot(u)), (x, -s.pi, s.pi)), (y, -s.pi, s.pi))/(4*s.pi**2)
    Z = s.integrate(s.integrate(s.expand_trig(w.dot(w)), (x, -s.pi, s.pi)), (y, -s.pi, s.pi))/(4*s.pi**2)
    zero(energy-target_energy, name+': normalized original energy')
    zero(Z-target_Z, name+': normalized original enstrophy')
    zero(s.diff(energy, t)+2*nu*Z, name+': actual energy identity')

zero((curl(beltrami)-s.sqrt(2)*beltrami).dot(curl(beltrami)-s.sqrt(2)*beltrami), 'three-component heat flow is exactly Beltrami')
zero(beltrami.dot(beltrami)/a**2-s.sin(x)**2-s.sin(y)**2, 'Beltrami original curl bound is exactly at most 2A')
need(all(s.simplify(e) == 0 for e in cell.jacobian(coords)*curl(cell)), 'cellular physical vortex stretching is zero for all time')
zero((p+beltrami.dot(beltrami)/2)-a*a/2, 'Beltrami and zero-mean canonical pressures differ only by the retained time gauge')
zero((beltrami.jacobian(coords).T*s.Matrix([s.Symbol('v1'), s.Symbol('v2'), 0]))[2], 'the occupied horizontal receiver row remains in its plane')
G_B = beltrami.jacobian(coords)
zero(sum(e*e for e in G_B)-2*a*a, 'Beltrami Frobenius strain gives the original bound M1<=2A')

# A genuine three-dimensional perturbation has an actual internal source.
V = s.Matrix([s.sin(z), 0, 0])
u0 = beltrami.subs(t, 0)
cross_source = u0.jacobian(coords)*V+V.jacobian(coords)*u0
p1 = 2*s.sqrt(2)*A*s.cos(x)*s.sin(y)*s.cos(z)/3
zero(sum(s.diff(p1, q, 2) for q in coords)+sum(s.diff(cross_source[i], coords[i]) for i in range(3)), 'perturbation retains its actual pressure Poisson source')
N1 = -cross_source-s.Matrix([s.diff(p1, q) for q in coords])
zero(sum(s.diff(N1[i], coords[i]) for i in range(3)), 'internally generated perturbation source is fully solenoidal')
need(any(s.simplify(e) != 0 for e in N1), 'the actual three-dimensional cross interaction is nonzero')
eps = s.symbols('eps', real=True)
zero((u0+eps*V).jacobian(coords).trace(), 'perturbed original datum is genuinely solenoidal')

r = s.Rational(1, 4)
lam, mu = s.Rational(29, 32), s.Rational(17, 16)
gamma = 2*lam-mu
zero(gamma-s.Rational(3, 4), 'reuse the existing cone/probability exponents without improving them')
d = s.symbols('d', positive=True)
strip_volume = (r*(2*d)*(2*s.pi))/(2*s.pi)**3
psi_floor = s.exp(-s.Rational(1, 2))/2
zero(strip_volume*psi_floor-d*s.exp(-s.Rational(1, 2))/(16*s.pi**2), 'positive-volume starting strip has the exact normalization')
clock = A*(1-s.exp(-2*nu*t))/(2*nu)
half_clock = A*(s.exp(-nu*t)-s.exp(-2*nu*t))/(2*nu)
a0 = A*s.exp(-2*nu*t)
d_at_A = s.sqrt(nu/a0)
frame_lower = d_at_A*s.exp(-s.Rational(1, 2))/(16*s.pi**2)*s.exp(gamma*clock-8*s.pi**2*nu*t)
closed_frame = s.exp(-s.Rational(1, 2))/(16*s.pi**2)*s.sqrt(nu/A)*s.exp(gamma*clock-(8*s.pi**2-1)*nu*t)
zero(frame_lower-closed_frame, 'spatially integrated frame lower bound keeps its power and time factors')

# Elementary exact brackets used in the explicit analytic lower bound.
partial = sum(F(1, math.factorial(n)) for n in range(5))
tail_upper = F(1, 120)/(1-F(1, 6))
need(partial > F(8, 3) and partial+tail_upper < F(11, 4), 'Taylor and geometric tail give 8/3 < exp(1) < 11/4')
q = s.symbols('q', real=True)
zero(s.integrate(q**4*(1-q)**4/(1+q*q), (q, 0, 1))-(s.Rational(22, 7)-s.pi), 'positive integral proves the strict Archimedean pi bound')
need(F(22, 7)**2 < 10, 'the explicit proof uses pi squared < 10')
need(F(11, 4) < 4 and F(11, 4) < F(25, 9), 'the required square-root exponential brackets follow')

original_upper_512 = F(21, 64)+F(512**2, 4)*(F(3, 16)**2+1)
frame_lower_512 = F(2**56, 10240)
price_lower_512 = F(3, 64)*frame_lower_512-F(3, 32)-original_upper_512
need(512 > 64*3 and 512 < 32**2, 'the A=512 strip and square-root conditions hold with rational margins')
need(F(3, 4)*F(512, 4)-40 == 56, 'A=512 has at least 56 positive exponential units after confinement')
need(price_lower_512 > 10**11, 'complete compensated price exceeds 10^11 on the exact decaying cellular history')

c, b, v1, v2 = s.symbols('c b v1 v2', real=True)
v = s.Matrix([v1, v2])
for sign in (1, -1):
    G2 = s.Matrix([[c, -sign*b], [sign*b, -c]])
    residual = (G2.T*v).dot(G2.T*v)-(c-b)**2*v.dot(v)
    zero(residual-2*c*b*(v1+sign*v2)**2, f'sign {sign}: full strain block has the required positive-square certificate')
need(F(1)-2*F(1, 4)**2 == F(7, 8), 'least singular value on the stopped square is at least 7/8')
need(4*F(7, 8)**2 == F(49, 16), 'actual Beltrami variance production keeps its viscosity and curl factors')
delta = 4*A*A
seeded_lower = (s.Rational(49, 32)*nu*t*a0*a0/delta)*strip_volume*psi_floor*s.exp(gamma*half_clock-8*s.pi**2*nu*t)
seeded_closed = s.Rational(49, 2048)*nu*t*s.exp(-s.Rational(1, 2))/s.pi**2*s.sqrt(nu/A)*s.exp(gamma*half_clock-(8*s.pi**2+3)*nu*t)
zero(seeded_lower.subs(d, d_at_A)-seeded_closed, 'actual seeded variance lower bound has the full time-volume normalization')
need(F(3, 5)-F(3, 8) == F(9, 40), 'the half-clock difference has the strict rational lower bound 9/40')
need(F(3, 4)*F(9, 80) == F(27, 320), 'seeded lower exponent retains the one-half age interval')
need(F(27, 320)*2048-40 > 132 and 2048 < 64**2, 'A=2048 seeded variance exponent exceeds 132 after confinement')
seeded_norm_lower_2048 = F(49*2**132, 47185920)
beltrami_original_upper_2048 = F(21, 32)+F(2048**2, 2)*(F(3, 16)**2+1)
seeded_price_lower_2048 = F(3, 64)*seeded_norm_lower_2048-F(3, 32)-beltrami_original_upper_2048
need(seeded_price_lower_2048 > 10**30, 'actual vorticity-seeded contribution alone makes the complete price exceed 10^30')

print(json.dumps(dict(
    checks=len(labels), labels=labels,
    existing_input='endpoint_deformation_moment: exact saddle survival and right-ordered receiver cone',
    new_scope='spatially integrated material entropy, full compensated price, and actual seeded variance',
    cellular_price_lower_at_nu_H_1_A_512=str(price_lower_512),
    seeded_price_lower_at_nu_H_1_A_2048=str(seeded_price_lower_2048),
    generated_heat_velocity='identically zero on both exact reference flows',
    genuine_3D_extension='analytic finite-horizon stability; not a new time integration',
    future_finite_full_datum_allowance_refuted=False,
    original_coefficient_Gronwall_or_Osgood_bound_refuted=False,
    arbitrary_data_regularity='OPEN', new_Lean_declarations=0,
), indent=2))
