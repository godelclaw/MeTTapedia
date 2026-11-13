"""Adapted phase compensation for an exact NS stochastic representation.

The finite operator and shear calculations are exact. Smooth-flow
identification and covariance comparison in README.md remain analytic;
no original-data deformation bound or new Lean theorem is claimed.
"""
import json
import sympy as s

import exact_noise_covariance as old

x = old.x
q, k = s.symbols('q k', real=True)
gamma = s.symbols('gamma', positive=True)
nu = gamma ** 2 / 2
theta = x[1] + q
e1, e2, e3 = [s.eye(3)[:, j] for j in range(3)]
sigmas = [s.cos(theta) * e1, s.sin(theta) * e1, e2, e3]
kappas = [k, 0, 0, 0]
zero, matrix_zero, require = old.zero, old.matrix_zero, old.require


def covector_lie(a, m):
    return m.jacobian(x) * a + a.jacobian(x).T * m


for a in sigmas:
    zero(old.div(a), 'every spatial noise field preserves volume')
matrix_zero(sum((a * a.T for a in sigmas), s.zeros(3)) - s.eye(3),
            'the complete frozen principal tensor is I')
for j in range(3):
    matrix_zero(sum((a[j] * a.jacobian(x) for a in sigmas), s.zeros(3)),
                'the complete spatial connection is zero')

v = s.Matrix([s.Function('v' + str(i))(*x) for i in range(3)])
for lie in (old.lie, covector_lie):
    matrix_zero(sum((lie(a, lie(a, v)) for a in sigmas), s.zeros(3, 1)) - old.lap(v),
                'both frozen vector and covector Lie Laplacians are exact')

phi = s.Function('phi')(*x)


def augmented_noise(j, value):
    return gamma * sum(sigmas[j][i] * s.diff(value, x[i]) for i in range(3)) + kappas[j] * s.diff(value, q)


c = gamma / 2 * sum((ka * a.diff(q) for ka, a in zip(kappas, sigmas)), s.zeros(3, 1))
generator = sum(augmented_noise(j, augmented_noise(j, phi)) for j in range(4)) / 2
zero(generator - nu * sum(s.diff(phi, xi, 2) for xi in x)
     - sum(c[i] * s.diff(phi, x[i]) for i in range(3)),
     'the actual augmented position generator retains the feedback drift')
matrix_zero(c + gamma * k * s.sin(theta) * e1 / 2,
            'the feedback drift has its exact sign and normalization')
zero(old.div(c), 'the compensating drift also preserves volume')

for lie in (old.lie, covector_lie):
    ito_noise = (gamma ** 2 / 2 * sum((lie(a, lie(a, v)) for a in sigmas), s.zeros(3, 1))
                 - gamma / 2 * sum((ka * lie(a.diff(q), v)
                                    for ka, a in zip(kappas, sigmas)), s.zeros(3, 1)))
    matrix_zero(ito_noise - nu * old.lap(v) + lie(c, v),
                'the transported tensor includes the temporal correction')
    matrix_zero(ito_noise + lie(c, v) - nu * old.lap(v),
                'changing the Stratonovich drift to u-c cancels the entire defect')

# Exact globally regular NS shear at nu=2. The observed initial mean must
# reproduce its actual equation, rather than injecting this extra field.
u0 = e3 * s.sin(x[0])
omega0 = old.curl(u0)
matrix_zero(u0.jacobian(x) * u0, 'the physical shear has no convection or pressure')
matrix_zero(old.lap(u0) + u0, 'the actual shear decays as exp(-nu t)')
c0 = c.subs({gamma: 2, q: 0})
force = -covector_lie(c0, u0)
defect = -old.lie(c0, omega0)
matrix_zero(force - k * e3 * s.cos(x[0]) * s.sin(x[1]),
            'the uncompensated projected velocity receives a solenoidal defect')
matrix_zero(old.curl(force) - defect, 'the velocity and vorticity defects agree')
matrix_zero(defect - k * s.Matrix([s.cos(x[0]) * s.cos(x[1]),
                                   s.sin(x[0]) * s.sin(x[1]), 0]),
            'the actual shear has a nonzero mean curl defect at the origin')
zero(old.div(force), 'pressure cannot absorb the solenoidal force')
require(defect.subs({xi: 0 for xi in x}) == k * e1,
        'a nonzero feedback coefficient gives a literal nonzero physical defect')

m = s.Matrix(s.symbols('m0:3', real=True))
Bs = [a.jacobian(x) for a in sigmas]
source = sum(((B * m) * (B * m).T for B in Bs), s.zeros(3))
matrix_zero(source - m[1] ** 2 * e1 * e1.T,
            'joint feedback covariance is positive and independent of this phase')

time = s.symbols('T', nonnegative=True)
viscosity = s.symbols('viscosity', positive=True)
amplitude = s.symbols('amplitude', real=True)
fluid_gradient = amplitude * s.exp(-viscosity * time) * u0.jacobian(x)
C = s.Matrix(3, 3, s.symbols('C0:9', real=True))
reaction = fluid_gradient * C + C * fluid_gradient.T
zero(reaction[0, 0], 'the first covariance reaction entry is zero on the actual shear')
zero(reaction[1, 1], 'the second covariance reaction entry is zero on the actual shear')
C22 = amplitude ** 2 * (1 + s.exp(-4 * viscosity * time) * s.cos(2 * x[0])) / 2
C11 = 2 * viscosity * time * C22
zero(s.diff(C22, time) - viscosity * s.diff(C22, x[0], 2), 'the retained C22 solves heat')
zero(s.diff(C11, time) - viscosity * s.diff(C11, x[0], 2) - 2 * viscosity * C22,
     'the complete C11 retains its positive covariance source')
zero(C22.subs(time, 0) - amplitude ** 2 * s.cos(x[0]) ** 2, 'the original second moment matches')
zero(C11.subs(time, 0), 'the original first-component variance is zero')

# Independent initial inverse-label calibration. Cross-noise area terms
# have zero expectation; E W1^2=E W2^2=t and E W1 W2=0.
t = s.symbols('t', nonnegative=True)
w1, w2 = s.symbols('w1 w2', real=True)
first = gamma * (s.cos(x[1]) * w1 + s.sin(x[1]) * w2)
second_moment = s.expand(first ** 2).subs({w1 ** 2: t, w2 ** 2: t, w1 * w2: 0})
zero(second_moment - gamma ** 2 * t, 'inverse-label variance has the full diffusion rate')
mean_shift = -gamma * k * s.sin(x[1]) * t / 2
observed_rate = -s.cos(x[0]) * mean_shift / t - s.sin(x[0]) * second_moment / (2 * t)
zero(observed_rate + nu * s.sin(x[0]) - gamma * k * s.cos(x[0]) * s.sin(x[1]) / 2,
     'inverse-label stochastic Taylor agrees with the projected velocity defect')

print(json.dumps({'algebra': 'PASS', 'frozen_spatial_generator': 'ordinary Laplacian',
                  'feedback_drift': '-gamma*k*sin(y+q)e1/2',
                  'NS_shear_at_nu_2': 'exp(-2t) sin(x)e3; actual pressure zero',
                  'uncompensated_velocity_defect': 'k cos(x) sin(y)e3',
                  'uncompensated_curl_defect_at_origin': 'k e1',
                  'correct_Stratonovich_drift': 'u-feedback_drift',
                  'remaining_covariance_source': '2nu E[m2^2] e1 tensor e1 >=0',
                  'decaying_shear_covariance': 'C22=A^2[1+exp(-4nu t)cos(2x)]/2; C11=2nu t C22',
                  'scope': 'finite algebra plus analytic mean/covariance identification; no original-data cap'},
                 sort_keys=True, indent=2))
