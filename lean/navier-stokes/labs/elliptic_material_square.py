"""Exact finite Fourier controls for an elliptic material square.

All velocity coefficients are i times rational vectors. Tensor coefficients
are real rational matrices. This is an initial PDE-jet calculation, not a
closed Fourier evolution or a continuation proof.
"""
from fractions import Fraction as F
import json
import fourier_interactions as ff
Z = (0, 0, 0)
I = tuple(tuple(F(i == j) for j in range(3)) for i in range(3))
ZERO = tuple((F(0), F(0), F(0)) for _ in range(3))
checks = []


def need(ok, label):
    if not ok:
        raise ArithmeticError(label)
    checks.append(label)


def clean(t):
    return {k: a for k, a in t.items() if any(x for row in a for x in row)}


def ta(*fields):
    out = {}
    for t in fields:
        for k, a in t.items():
            b = out.get(k, ZERO)
            out[k] = tuple(tuple(b[i][j] + a[i][j] for j in range(3)) for i in range(3))
    return clean(out)


def ts(c, t):
    return clean({k: tuple(tuple(c*x for x in row) for row in a) for k, a in t.items()})


def grad(u):
    return clean({k: tuple(tuple(-a[i]*k[j] for j in range(3)) for i in range(3)) for k, a in u.items()})


def lap(t):
    return clean({k: tuple(tuple(-ff.radius_squared(k)*x for x in row) for row in a) for k, a in t.items()})


def tmul(a, b):
    out = {}
    for p, x in a.items():
        for q, y in b.items():
            k = tuple(p[i]+q[i] for i in range(3))
            old = out.get(k, ZERO)
            out[k] = tuple(tuple(old[i][j]+sum(x[i][v]*y[v][j] for v in range(3)) for j in range(3)) for i in range(3))
    return clean(out)


def transpose(t):
    return {k: tuple(tuple(a[j][i] for j in range(3)) for i in range(3)) for k, a in t.items()}


def advt(u, t):
    out = {}
    for p, a in u.items():
        for q, b in t.items():
            k = tuple(p[i]+q[i] for i in range(3))
            c = -ff.dot(a, q)
            old = out.get(k, ZERO)
            out[k] = tuple(tuple(old[i][j]+c*b[i][j] for j in range(3)) for i in range(3))
    return clean(out)


def advv(u, v):
    out = {}
    for p, a in u.items():
        for q, b in v.items():
            k = tuple(p[i]+q[i] for i in range(3))
            c = -ff.dot(a, q)
            old = out.get(k, ff.ZERO)
            out[k] = tuple(old[i]+c*b[i] for i in range(3))
    return {k: a for k, a in out.items() if any(a)}


def primitive(t):
    out = {}
    for k, a in t.items():
        r = ff.radius_squared(k)
        if not r:
            continue
        v = tuple(sum(a[i][j]*k[j] for j in range(3))/r for i in range(3))
        out[k] = ff.project(k, v)
    return {k: a for k, a in out.items() if any(a)}


def tensor_pair(t, s):
    return sum((sum(t[k][i][j]*s.get(k, ZERO)[i][j] for i in range(3) for j in range(3)) for k in t), F(0))


def curl_tensor(u):
    omega = {k: tuple(-x for x in ff.cross(k, a)) for k, a in u.items()}
    out = {}
    for p, a in omega.items():
        for q, b in omega.items():
            k = tuple(p[i]+q[i] for i in range(3))
            old = out.get(k, ZERO)
            out[k] = tuple(tuple(old[i][j]+a[i]*b[j] for j in range(3)) for i in range(3))
    bound = sum(abs(x) for a in omega.values() for x in a)
    return clean(out), bound*bound


def sin_mode(k, axis):
    v = tuple(-F(1, 2) if j == axis else F(0) for j in range(3))
    return {k: v, tuple(-x for x in k): tuple(-x for x in v)}


base = ff.add(sin_mode((0, 1, 0), 0), sin_mode((0, 0, 1), 1), sin_mode((1, 0, 0), 2))
source = ff.B(base, base)


def fixture(b, sign=1):
    u = ff.scale(sign, ff.add(base, ff.scale(b, source)))
    label = f'{sign};{b}'
    g = grad(u)
    seed, delta = curl_tensor(u)
    B = ts(1/delta, seed)
    T = ta({Z: I}, B)
    a = primitive(B)
    stretch = ta(tmul(g, T), tmul(T, transpose(g)))
    stretch_B = ta(tmul(g, B), tmul(B, transpose(g)))
    comm = ff.add(advv(u, a), ff.scale(-1, primitive(advt(u, B))))
    R_B = ff.add(primitive(stretch_B), comm)
    R = ff.add(ff.scale(-1, u), R_B)
    need(primitive(ta(g, transpose(g))) == ff.scale(-1, u), f'{label}: isotropic seed source is exactly -u')
    nu = F(2, 7)
    T_t = ta(ts(nu, lap(T)), stretch, ts(-1, advt(u, T)))
    a_t = primitive(T_t)
    direct_R = ff.add(a_t, advv(u, a), ff.scale(nu, ff.A(a)))
    need(direct_R == R, f'{label}: complete material primitive equation')
    need(all(ff.dot(k, v) == 0 for k, v in a.items()), f'{label}: primitive is solenoidal')
    need(all(ff.dot(k, v) == 0 for k, v in u.items()), f'{label}: actual initial velocity is solenoidal')
    need(Z in T and T[Z] != I, f'{label}: retain tensor zero mode')
    need(all(u.get(tuple(-x for x in k), ff.ZERO) == tuple(-x for x in v) for k, v in u.items()), f'{label}: imaginary odd velocity coefficients give a real fluid')
    need(all(T.get(tuple(-x for x in k), ZERO) == v for k, v in T.items()), f'{label}: real even material tensor is retained')
    trace_g2 = {k: sum(v[i][i] for i in range(3)) for k, v in tmul(g, g).items()}
    need(trace_g2.get(Z, 0) == 0, f'{label}: canonical pressure Poisson source has zero mean')
    pressure = {k: v/ff.radius_squared(k) for k, v in trace_g2.items() if any(k) and v}
    pressure_accel = {k: tuple(-p*x for x in k) for k, p in pressure.items()}
    projected_accel = ff.B(u, u)
    need(ff.add(ff.scale(-1, advv(u, u)), pressure_accel) == projected_accel, f'{label}: canonical pressure reconstructs the complete NS acceleration')
    st = tensor_pair(g, T)
    need(ff.pair(ff.A(u), a) == -st, f'{label}: full strain primitive pairing')
    u_t = ff.add(ff.scale(-nu, ff.A(u)), ff.B(u, u))
    Xprime = ff.pair(u_t, a) + ff.pair(u, a_t)
    need(Xprime == 2*nu*st+ff.pair(u, R), f'{label}: both heat derivatives give factor two')
    ell, H = F(3, 16), F(5, 3)
    z = ff.add(a, ff.scale(-ell*H, u))
    z_t = ff.add(a_t, ff.scale(-ell*H, u_t))
    # J' is replaced by its previously derived full material-entropy law.
    # The symbolic entropy diffusion appears identically on both sides.
    corrected_rate = 2*ell*st+ff.pair(z, z_t)/(nu*H)
    rhs = ff.pair(z, R)/(nu*H)-ff.pair(ff.A(a), a)/H-ell*ell*H*ff.pair(ff.A(u), u)
    need(corrected_rate == rhs, f'{label}: completed-square physical defect with all velocity sources')
    need(ff.pair(comm, comm) > 0, f'{label}: the material commutator cannot be omitted')
    return {
        'b': str(b), 'sign': sign, 'delta': str(delta), 'modes_u': len(u), 'modes_T': len(T),
        'pressure_modes': len(pressure), 'commutator_norm2': str(ff.pair(comm, comm)),
        'E': str(ff.pair(u, u)), 'Z': str(ff.pair(ff.A(u), u)),
        'u_a': str(ff.pair(u, a)), 'a_RB': str(ff.pair(a, R_B)),
        'u_RB': str(ff.pair(u, R_B)), 'strain_T': str(st),
        'a_norm2': str(ff.pair(a, a)), 'source_norm2': str(ff.pair(R_B, R_B)),
    }


reports = [fixture(b) for b in (F(0), F(1, 2), F(1), F(9, 8))] + [fixture(F(1, 2), -1)]
plus, minus = reports[1], reports[-1]
ell = F(3, 16)
need(F(plus['u_a']) == -F(1, 64) and F(minus['u_a']) == F(1, 64), 'reversing the actual fluid changes the cross-stock sign')
initial_entropy_upper = F(21, 16)*F(minus['Z'])/F(minus['delta'])
raw_upper = initial_entropy_upper-ell*32*F(minus['u_a'])
need(initial_entropy_upper == F(35, 512) and raw_upper == -F(13, 512), 'uncompleted stock is negative at finite amplitude A=32nu')
H = F(1, 100)
plus_work = F(plus['a_RB'])-ell*H*F(plus['u_RB'])
minus_work = F(minus['a_RB'])-ell*H*F(minus['u_RB'])
need(plus_work > 0 and minus_work < 0, 'complete residual work has both signs for same-energy opposite original fluids')
need(plus['delta'] == minus['delta'] and plus['E'] == minus['E'] and plus['a_norm2'] == minus['a_norm2'], 'the phase comparison preserves the original seed and energy')
for nu, H in ((F(2, 7), F(5, 3)), (F(7, 3), F(1, 100))):
    u = (F(2, 3), F(-1, 2), F(5, 7))
    a = (F(-2, 5), F(1, 3), F(7, 4))
    z = tuple(a[i]-ell*H*u[i] for i in range(3))
    J, E = F(7, 11), ff.dot(u, u)
    E0 = E+F(5, 13)
    K = J+ff.dot(z, z)/(2*nu*H)
    lhs = -ff.dot(z, u)/(nu*H)-K/H-E0/(2*nu)
    rhs = -J/H-ff.dot(tuple(z[i]+H*u[i] for i in range(3)), tuple(z[i]+H*u[i] for i in range(3)))/(2*nu*H*H)+(E-E0)/(2*nu)
    need(lhs == rhs and rhs < 0, f'{nu};{H}: original-energy bank keeps the complete negative slack')
print(json.dumps({
    'checks': len(checks), 'labels': checks, 'fixtures': reports,
    'raw_stock_upper_at_A_over_nu_32': str(raw_upper),
    'residual_work_at_H_1_over_100': {'positive': str(plus_work), 'negative': str(minus_work)},
    'scope': 'exact finite initial PDE jets and algebra; no arbitrary-history payment or new Lean theorem',
}, indent=2))
