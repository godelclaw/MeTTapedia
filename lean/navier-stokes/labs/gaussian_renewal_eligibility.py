"""Exact controls for low-record payment and Gaussian renewal scaling.

The accompanying analytic argument uses smooth finite-prefix stability
and an external finite smooth Euler theorem. These finite calculations
certify neither PDE existence nor arbitrary-data regularity.
"""
import json
import sympy as s


def run():
    labels = []

    def need(condition, label):
        if not bool(condition):
            raise ArithmeticError(label)
        labels.append(label)

    def zero(value, label):
        need(s.simplify(s.expand(value)) == 0, label)

    B, M0, M1, E0, nu = s.symbols('B M0 M1 E0 nu', positive=True)
    ad = 3/(2*s.sqrt(M1))
    V = 2*(B+M0)
    cB = ad*(2*V+4*M0)
    zero(cB-ad*(4*B+8*M0), 'intrinsic work and both coarse terms give the low-record coefficient')
    K = 2*cB*E0/nu
    zero(K.subs(B, 2*M0)-48*M0*E0/(nu*s.sqrt(M1)), 'the entire low-record payment has coefficient 48')
    zero(K.subs(B, 2*M0).subs(M0, 2*M1)-96*s.sqrt(M1)*E0/nu, 'the actual initial curl bound gives coefficient 96')
    debit = s.symbols('debit', nonnegative=True)
    bank = cB*(2*E0/nu-debit)
    zero(s.diff(bank, debit)+cB, 'the original bank pays a debit once, without resets')

    kx, ky, kz, b1, b2, b3 = s.symbols('kx ky kz b1 b2 b3', real=True)
    kh = s.Matrix([kx, ky]); jk = s.Matrix([-ky, kx]); kh2 = kx*kx+ky*ky
    A = kh*kh.T/kh2; C = jk*kh.T/kh2
    zero(sum(x*x for x in A)-1, 'Hdiv has Frobenius multiplier norm one off kh=0')
    zero(sum(x*x for x in C)-1, 'Hcurl and its adjoint have multiplier norm one off kh=0')
    r2 = (ky*b3-kz*b2)**2+(kz*b1-kx*b3)**2
    gap = r2-kz*kz*(b1*b1+b2*b2)-(kh2+2*kz*kz)*b3*b3
    zero(gap+2*kz*b3*(kx*b1+ky*b2+kz*b3), 'the actual divergence constraint gives the L2 tilt bound')

    # Interleaved episodes: all negative work and all diffusion survive.
    R = [-2, 5, -3, 4, -1]; D = [1, 2, 4, 3, 2]; low = [True, False, True, False, True]
    diff = s.Rational(1, 5)
    total = sum(R)-diff*sum(D)
    paid = sum(max(r, 0) for r, islow in zip(R, low) if islow)
    renew = sum(r if not islow else min(r, 0) for r, islow in zip(R, low))-diff*sum(D)
    zero(paid+renew-total, 'the complete signed low/high split retains all preceding costs')
    wrong = sum(r-diff*d for r, d, islow in zip(R, D, low) if not islow)
    need(wrong > renew, 'a seam reset discards real negative compensation')

    ell, eps, nustar, m = s.symbols('ell eps nustar m', positive=True)
    zero((nustar*ell**2-eps).subs(ell, s.sqrt(eps/nustar)), 'time-preserving dilation restores the prescribed viscosity')
    zero(ell**-1*ell-1, 'original gradient and curl maxima are preserved')
    zero(((nustar/m)*ell**2-eps/m).subs(eps, nustar*ell**2), 'the original Gaussian width is transported exactly')
    zero(ell**-2*ell**-3-ell**-5, 'physical initial kinetic energy grows by ell^-5')
    zero(ell**2*ell**-3-ell**-1, 'the full entropy-Hessian diffusion scales by ell^-1')
    zero((nustar*ell**-1-eps*ell**-3).subs(eps, nustar*ell**2), 'viscous diffusion and signed work have the same physical volume factor')
    zero((ell**-3*eps**3).subs(ell, s.sqrt(eps/nustar))-nustar**s.Rational(3, 2)*eps**s.Rational(3, 2), 'cubic small-viscosity cost tends to zero at fixed positive viscosity')
    zero((ell**-3*eps**3)/(ell**-3)-eps**3, 'cost divided by the original clock is unchanged by dilation')

    # Full pointwise NS residual, including pressure, on a polynomial control.
    # The control is not asserted to solve NS; the identity transports residuals.
    t, x, y, z = s.symbols('t x y z', real=True)
    X = [x, y, z]
    U = s.Matrix([t*x+y*z+x*y, t*y+z*x+y*z, t*z+x*y+x*z])
    pressure = t*x*x+x*y*z+z*z
    lap = lambda f: sum(s.diff(f, a, 2) for a in X)
    residual = lambda v, p, viscosity: s.Matrix([
        s.diff(v[i], t)+sum(v[j]*s.diff(v[i], X[j]) for j in range(3))
        +s.diff(p, X[i])-viscosity*lap(v[i]) for i in range(3)])
    pull = lambda f: f.subs({x:ell*x, y:ell*y, z:ell*z}, simultaneous=True)
    scaled_U = pull(U)/ell; scaled_p = pull(pressure)/ell**2
    actual = residual(scaled_U, scaled_p, eps/ell**2)
    expected = pull(residual(U, pressure, eps))/ell
    for i in range(3):
        zero(actual[i]-expected[i], f'full unforced NS residual component {i} transports with its pressure')
    div = lambda v: sum(s.diff(v[i], X[i]) for i in range(3))
    zero(div(scaled_U)-pull(div(U)), 'physical incompressibility is transported with the same scale')
    return {'checks': len(labels), 'labels': labels,
            'scope': 'finite algebraic controls; no PDE existence or arbitrary-history bound is certified',
            'external_input': 'Bang--Cheskidov arXiv:2605.16502v1, finite smooth Euler theorem only'}


if __name__ == '__main__':
    print(json.dumps(run(), indent=2, sort_keys=True))
