"""Exact source and scaling checks for coherent critical-window pressure.

Compact solenoidal localization, uniform viscous/Euler local intervals
and the coupled stochastic comparison are analytic in README.md. These
finite identities do not certify an actual PDE interval or SDE in Lean.
The construction concerns a prepared pulse, not unlimited renewal or
an obstruction to a full-original-datum allowance.
"""

import json
from fractions import Fraction as Q

import sympy as s

import pressure_history_source as f
from caloric_tangent_projection import normalize
from coercive_vorticity_forecast import add, grad_square, mean, scaled
from current_spectrum_renewal import nonlinear
from cyclic_pressure_history import seed
from pressure_forecast_payment import require, zero


def core():
    U = normalize(seed(Q(1)))
    V = add(U, scaled(Q(1, 4), normalize(nonlinear(U))))
    potential = [f.green(a) for a in f.curl(V)]
    for x, y in zip(f.curl(potential), V):
        f.equal(x, y, 'one bounded periodic vector potential reconstructs the entire core')
    for row in V:
        for k, a in row.items():
            require(row.get(tuple(-j for j in k), f.ZERO) == -a,
                    'the core is odd under full inversion')
    for k in set().union(*V):
        rotated_k = (k[1], k[2], k[0])
        for i in range(3):
            require(V[i].get(rotated_k, f.ZERO) == V[(i+1) % 3].get(k, f.ZERO),
                    'the entire core, not only its central gradient, has the threefold symmetry')
    B, w = f.jac(V), f.curl(V)
    g = mean(f.dot(w, f.matvec(B, w)))
    require(g == s.Rational(3, 16) > 0, 'the complete initial physical enstrophy production is positive')
    B0 = s.Matrix([[s.Rational(f.evaluate(a)) for a in row] for row in B])
    w0 = s.Matrix([s.Rational(f.evaluate(a)) for a in w])
    lapw = s.Matrix([s.Rational(f.evaluate(f.lap(a))) for a in w])
    e = s.Matrix([1, 1, 1])/s.sqrt(3)
    n = s.Matrix([1, -1, 0])/s.sqrt(2)
    m = n.cross(e)
    O = s.Matrix.vstack(m.T, n.T, e.T)
    zero(O*O.T-s.eye(3), 'the core rotation is orthogonal')
    zero(O.det()-1, 'the rotation preserves curl and orientation')
    Sr = O*(B0+B0.T)*O.T/2
    wr = O*w0
    zero(Sr-s.diag(-s.Rational(3, 8), -s.Rational(3, 8), s.Rational(3, 4)),
         'the actual core vorticity is aligned with positive axial strain')
    zero(wr-s.Matrix([0, 0, -5*s.sqrt(3)/4]), 'the physical direction is the axial direction')
    zero(lapw+s.Rational(6, 5)*w0, 'the nonzero viscous vorticity correction is retained')
    lapS = [[f.scale(Q(1, 2), f.lap(f.add(B[i][j], B[j][i]))) for j in range(3)] for i in range(3)]
    LS0 = s.Matrix([[s.Rational(f.evaluate(a)) for a in row] for row in lapS])
    zero((e.T*LS0*e)[0]+s.Rational(1, 2), 'the viscous axial-strain correction is also retained')
    cycle = s.Matrix([[0, 1, 0], [0, 0, 1], [1, 0, 0]])
    rz = s.simplify(O*cycle*O.T)
    zero(rz*s.Matrix([0, 0, 1])-s.Matrix([0, 0, 1]), 'the cyclic symmetry fixes the axial direction')
    zero(s.trace(rz), 'the core has a genuine threefold rotation')
    return {'periodic_g': str(g), 'periodic_Z': str(mean(f.dot(w, w))),
            'periodic_Pal': str(grad_square(w)), 'axial_alpha': '3/4',
            'vorticity_Laplacian_ratio': '-6/5', 'axial_strain_Laplacian': '-1/2',
            'compactification': 'curl(chi_R potential), radial chi_R=1 near zero; g/R^3 tends to (3/16) int chi^3>0',
            'scope': 'finite full Fourier core and exact local jets; compact cutoff argument analytic'}


def pressure_parents():
    x, y, z = xyz = s.symbols('x y z', real=True)
    radius2 = x*x+y*y+z*z
    phi = s.Function('phi')(radius2)
    W = s.Matrix([-z*phi, 0, x*phi])
    B = W.jacobian(xyz)
    curl = lambda a: s.Matrix([s.diff(a[2], y)-s.diff(a[1], z),
                              s.diff(a[0], z)-s.diff(a[2], x),
                              s.diff(a[1], x)-s.diff(a[0], y)])
    w = curl(W)
    zero(s.trace(B), 'each radial swirl parent is exactly incompressible')
    zero(w.dot(B*w), 'each parent has zero own scalar stretching initially')
    G = 1/(4*s.pi*s.sqrt(radius2))
    M, d, K, pc, c, mu = s.symbols('M d K pcore c mu', positive=True)
    p = -M*s.diff(G, y, 2)
    H = s.hessian(p, xyz)
    zz = s.simplify(H[2, 2].subs({x: d, y: 0, z: 0}))
    zero(zz+3*M/(4*s.pi*d**5), 'the exact exterior quadrupole supplies negative axial pressure curvature')
    total = 6*K*K*zz
    zero(total+9*K*K*M/(2*s.pi*d**5), 'all six symmetric parents reinforce the same physical pressure')
    strength = (pc+s.Rational(41, 16))*2*s.pi*d**5/(9*M)
    zero(total.subs(K*K, strength)+pc+s.Rational(41, 16), 'the prescribed original parent strength dominates the core pressure')
    alpha_rate_lower = 2*c*c-mu*c/2
    require(alpha_rate_lower.subs(mu, c/4) > 0, 'positive-viscosity axial acceleration has a strict original-profile margin')
    magnitude_rate_lower = 3*c/4-s.Rational(6, 5)*mu
    require(magnitude_rate_lower.subs(mu, c/4) > 0, 'the same actual core initially amplifies its own vorticity')
    return {'exterior_pressure': '-M partial_22(1/(4pi|x|)); M=int phi^2 x1^2>0',
            'parent_count': 6, 'centers': '+/- d R_z(2pi j/3)e1, j=0,1,2',
            'complete_parent_P33': str(total),
            'K_squared': '(abs(Pcore33)+41/16)*2pi d^5/(9M)',
            'normalized_profile': 'V=c(core+K sum parents), c=1/sqrt(Ecore+12K^2M)',
            'alpha_rate_lower': str(alpha_rate_lower),
            'relative_vorticity_rate_lower': str(magnitude_rate_lower),
            'scope': 'exact initial source algebra; later complete pressure comes from actual coupled NS'}


def noise_and_scaling():
    lam, nu, h, Om0 = s.symbols('Lambda nu h Omega0', positive=True)
    amplitude, clock, mu = lam**s.Rational(3, 2), lam**s.Rational(5, 2), nu/s.sqrt(lam)
    zero(amplitude**2/lam**3-1, 'the original kinetic energy stays exactly one')
    zero(amplitude*clock-amplitude**2*lam, 'the physical time derivative and nonlinearity have the same coefficient')
    zero(nu*amplitude*lam**2/(amplitude*clock)-mu, 'the actual effective viscosity is nu/sqrt(Lambda)')
    T, parent_radius = h/clock, 1/lam
    Omega = Om0*clock
    zero(s.sqrt(nu*T)/parent_radius-s.sqrt(mu*h), 'Brownian travel is small relative to the physical parent')
    zero(lam**5/clock-lam**s.Rational(5, 2), 'the signed pressure integral has its full critical size')
    zero(clock*s.sqrt(mu)-s.sqrt(nu)*lam**s.Rational(9, 4), 'the noise comparison error has the smaller nine-tenths power')
    zero(lam**s.Rational(9, 4)-(Omega/Om0)**s.Rational(9, 10), 'the error exponent is 9/10 of the vorticity exponent')
    L, age = s.symbols('L age', positive=True)
    doob = 2*mu*s.exp(2*L*age)*(4*3*age)
    zero(doob-24*mu*age*s.exp(2*L*age), 'three-dimensional Brownian maximal estimate and drift Gronwall retain the constant')
    Z0, Z, g, Pal = s.symbols('Z0 Z g Pal', positive=True)
    kappa = 2**36*lam**2*Z0/nu**3
    physical_rate = 2*lam**s.Rational(9, 2)*g-nu*lam**4*Pal-kappa*(lam**2*Z)**2
    zero(s.limit(physical_rate/lam**6, lam, s.oo)+2**36*Z0*Z**2/nu**3,
         'the complete original enstrophy credit pays this prepared pulse at large concentration')
    return {'actual_scaling': 'u_Lambda(t,x)=Lambda^(3/2)v_mu(Lambda^(5/2)t,Lambda x), mu=nu/sqrt(Lambda)',
            'fixed_quantities': 'initial E=1; physical nu>0 fixed; prescribed H=1',
            'initial_peak': str(Omega), 'critical_time': str(T),
            'parent_to_critical_length_ratio': 'sqrt(nu T)/R=sqrt(mu h) proportional to Omega^(-1/10)',
            'signed_pressure_history': 'Q_Lambda=Lambda^(5/2) Q_mu >= c Lambda^(5/2)',
            'noise_error': 'O(sqrt(nu) Lambda^(9/4))=O(Omega^(9/10))',
            'raw_deformation_amplification': 'first directional moment tends to an Euler factor strictly greater than one on this interval',
            'original_credit_test': 'Sphys rate/exp(kappa0E/(2nu))/Lambda^6 tends to -2^36 Z0(V) Z_Euler(s)^2/nu^3<0',
            'no_power_gain_on_leading_input': True}


def orders_and_symmetry():
    B = s.Matrix(3, 3, s.symbols('b0:9'))
    rotation = s.Matrix([[-s.Rational(1, 2), -s.sqrt(3)/2, 0],
                         [s.sqrt(3)/2, -s.Rational(1, 2), 0], [0, 0, 1]])
    variables = list(B)
    solution = next(iter(s.linsolve(list(rotation*B-B*rotation)+[s.trace(B)], variables)))
    commuting = s.Matrix(3, 3, solution)
    for i in (0, 1):
        zero(commuting[i, 2], 'threefold symmetry forbids mixing the axial column')
        zero(commuting[2, i], 'threefold symmetry also forbids mixing the axial row')
    zero(commuting[0, 0]-commuting[1, 1], 'the physical symmetric horizontal strain is isotropic at the center')
    zero(commuting[0, 1]+commuting[1, 0], 'the remaining horizontal part is rigid rotation')
    M = s.Matrix(3, 3, s.symbols('m0:9'))
    A = s.Matrix(3, 3, s.symbols('a0:9'))
    e3 = s.Matrix([0, 0, 1])
    zero((M*B)*A+M*(-B*A), 'inverse-label differentiation retains the RIGHT ordered matrix equation')
    zero((M*B).T*e3-B.T*(M.T*e3), 'the fixed endpoint row evolves with the transposed gradient on the left')
    z = s.Matrix(s.symbols('z0:3', real=True))
    zero(z.dot(B*z)-z.dot((B+B.T)*z/2), 'the directional norm growth keeps the signed strain')
    return {'central_gradient': '[[a,-b,0],[b,a,0],[0,0,-2a]] by actual odd/C3 symmetry',
            'forward': 'Jprime=B J', 'lookback_inverse': 'Mprime=M B',
            'lookback_row': '(M^T e3)prime=B^T(M^T e3)',
            'finite_noise_direction_equals_physical_direction_claimed': False}


def main():
    print(json.dumps({'physical_core': core(), 'full_pressure_parents': pressure_parents(),
        'physical_noise_scaling': noise_and_scaling(), 'matrix_orders_and_symmetry': orders_and_symmetry(),
        'analytic_scope': 'compact full unforced R3 histories, global enstrophy growth, actual forward noise and fixed-endpoint lookback noise',
        'stochastic_and_PDE_newly_Lean_certified': False,
        'prepared_pulse': True, 'renewed_only_above_full_datum_threshold_refuted': False,
        'finite_original_Bphys_refuted': False, 'indefinite_renewal_constructed': False,
        'arbitrary_data_R3_and_T3_regularity': 'OPEN'}, indent=2, sort_keys=True))


if __name__ == '__main__':
    main()
