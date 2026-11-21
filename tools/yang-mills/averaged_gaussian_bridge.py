#!/usr/bin/env python3
"""Complete Gaussian curvature bridges for the averaged Wilson block.

The current side is L. A bridge of depth r starts on side 2^r L, with the
same Gaussian penalty 4 at every level. The incoming reference depth j
retains the complete Maxwell propagator after j earlier Gaussian steps.
This is the finite physical Gaussian quotient, not the nonlinear SU(2)
Haar law. Flat charged connections use adjoint phases theta; neutral and
charged physical modes are retained. Covariant zero modes have zero curl.

With b=2^r, G_mu(k)=sum_{a=0}^{b-1} exp(i a k_mu), the raw block symbol is
q_mu=b^-4 product_nu(G_nu) G_mu. Conditional curvature is reconstructed
from C_j q* P_(j+r), including the alias factor b^-4, the full anisotropic
propagator and its weighted gauge projection. One- and two-step rooted
49-coordinate solves check this formula independently in their stated cases.
The output records which checks actually ran.

The Haar chart, nonlinear score variance, generated kinetic matching and
local/reference partition ratio are absent. Finite sampled LP optima and
finite Fourier L1 envelopes do not prove a volume/depth-uniform inequality.
Rounding errors are diagnostics, not rigorous error enclosures.

Example:
  python3 averaged_gaussian_bridge.py --side 3 --depth 2 --output bridge.json

The neutral LP removes only gauge and zero-curvature harmonic freedoms.
It is not applied to charged fields. Their curvature envelope uses the
complex covariant curl directly, without fixing charged wrapping modes.
Optional --arrays saves the full Fourier symbol and spatial kernel.
Use --suite to reproduce the recorded finite neutral and charged checks.
With --charged-lp, bound each charged coarse curvature by an inscribed
regular polygon in the complex unit disk, and retain Coulomb gauge. The
resulting LP gives feasible lower bounds and a circumscribed-polygon upper
estimate. Both remain floating-point diagnostics, without certified roundoff.
Requires the dependencies of averaged_conditional_centers.py.
"""
from pathlib import Path
from datetime import datetime, timezone
import itertools, json, hashlib, time, argparse, platform
import scipy
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import hstack, vstack
public = Path(__file__).resolve().parent
import averaged_conditional_centers as cc
import averaged_haar_importance as haar

def covariant_fine_row(p, parity, phase):
    """The actual fine (0,1) curl in rooted cell coordinates, including flat adjoint phases."""
    e = haar.bits[parity]
    row = np.zeros(64, complex)
    row[4 * parity] = 1
    row[4 * parity + 1] = -1
    for (mu, direction, sign) in [(0, 1, 1), (1, 0, -1)]:
        nxt = e.copy()
        nxt[mu] = 1 - nxt[mu]
        row[4 * haar.index[tuple(nxt)] + direction] += sign * np.exp(1j * phase[mu]) * (np.exp(1j * p[mu]) if e[mu] else 1)
    return row[haar.free]

def direct_one_schur(p, phase, alpha):
    """One independent rooted elimination of the bare Maxwell form."""
    (m, q) = haar.cell_operators(p, phase / 4)
    m = m[np.ix_(haar.free, haar.free)]
    q = q[:, haar.free]
    return alpha * np.eye(4) - alpha ** 2 * q @ np.linalg.solve(m + alpha * q.conj().T @ q, q.conj().T)

def direct_two_step(p, alpha, phase):
    """Compose two rooted conditional means, retaining all intermediate momentum aliases."""
    ks = [p / 2 + np.pi * bit for bit in haar.bits]
    priors = np.array([direct_one_schur(k, phase / 2, alpha) for k in ks])
    prior = cc.alias_matrix(p, priors)[np.ix_(haar.free, haar.free)]
    (_, q) = haar.cell_operators(p, phase / 4)
    q = q[:, haar.free]
    current = np.linalg.solve(prior + alpha * q.conj().T @ q, alpha * q.conj().T)
    cell = np.zeros((64, 4), complex)
    cell[haar.free] = current
    cell = cell.reshape((16, 4, 4))
    aliases = []
    fine_rows = []
    for k in ks:
        aliases.append(np.einsum('e,eij->ij', np.exp(-1j * haar.bits @ k), cell) / 16)
        (m, q) = haar.cell_operators(k, phase / 8)
        m = m[np.ix_(haar.free, haar.free)]
        q = q[:, haar.free]
        r = np.linalg.solve(m + alpha * q.conj().T @ q, alpha * q.conj().T)
        fine_rows.append(np.array([covariant_fine_row(k, a, phase / 4) @ r for a in range(16)]))
    result = np.empty((4,) * 4 + (4,), complex)
    for eps in itertools.product(range(4), repeat=4):
        t = np.array(eps) // 2
        f = tuple(np.array(eps) % 2)
        a = haar.index[f]
        result[eps] = sum((np.exp(1j * k @ t) * (rows[a] @ am) for (k, rows, am) in zip(ks, fine_rows, aliases)))
    return result

def bridge_symbol(side, depth, alpha=4.0, theta=None, incoming_depth=0):
    """Curvature at Gaussian level j, conditioned r steps later.

    All Gaussian soft penalties are alpha. The diagonal propagator representative
    and exact ordered block are used modulo gradients, never scalar stiffness fits.
    Fourier variables are normalized by the number of sites at their own level.
    """
    b = 2 ** depth
    theta = np.zeros(4) if theta is None else np.array(theta)
    bits = np.array(list(itertools.product(range(b), repeat=4)))
    shape = (b,) * 4
    eps = bits.reshape(shape + (4,))
    symbols = np.zeros((side,) * 4 + shape + (4,), complex)
    variance_cache = {}

    def variance_at(angle, level):
        folded = np.remainder(angle, 2 * np.pi)
        folded = np.minimum(folded, 2 * np.pi - folded)
        order = np.argsort(folded)
        key = (level, tuple(folded[order]))
        if key not in variance_cache:
            variance_cache[key] = cc.generated_variances(np.array(key[1]), level, alpha)
        result = np.empty(4)
        result[order] = variance_cache[key]
        return result
    checks = {'ward': 0.0, 'kernel_imaginary': 0.0,
              'zero_covariant_modes': 0}
    if depth == 1:
        checks['one_step_reference'] = 0.0
    if depth == 2 and incoming_depth == 0:
        checks['two_step_reference'] = 0.0
    for x in itertools.product(range(side), repeat=4):
        p = 2 * np.pi * np.array(x) / side
        angle = np.remainder(p + theta + np.pi, 2 * np.pi) - np.pi
        D = np.expm1(1j * angle)
        if not np.any(angle):
            checks['zero_covariant_modes'] += 1
            if depth == 1:
                m, q = haar.cell_operators(p, theta / 4)
                q = q[:, haar.free]
                m = m[np.ix_(haar.free, haar.free)]
                if incoming_depth:
                    priors = [cc.generated_precision(
                        (p + theta) / 2 + np.pi * bit,
                        incoming_depth, alpha) for bit in haar.bits]
                    m = cc.alias_matrix(p, np.array(priors))[
                        np.ix_(haar.free, haar.free)]
                r = np.linalg.solve(m + alpha * q.conj().T @ q,
                                    alpha * q.conj().T)
                error = max(float(abs(covariant_fine_row(
                    p, a, theta / 2) @ r).max()) for a in range(16))
                checks['zero_mode_reference'] = max(
                    checks.get('zero_mode_reference', 0.0), error)
            continue
        k = (p + theta + 2 * np.pi * bits) / b
        d = np.expm1(1j * k)
        lam = (abs(d) ** 2).sum(axis=1)
        geom = np.ones(k.shape, complex) * b
        np.divide(D[None, :], d, out=geom, where=abs(d) > 1e-12)
        raw = geom.prod(axis=1)[:, None] * geom / b ** 4
        variance = variance_at(p + theta, incoming_depth + depth)
        precision = cc.precision_from_variances(p + theta, variance)
        checks['ward'] = max(checks['ward'], float(abs(precision @ D).max()))
        curlrow = np.zeros(k.shape, complex)
        curlrow[:, 0] = -d[:, 1]
        curlrow[:, 1] = d[:, 0]
        fine_variance = np.array([variance_at(z, incoming_depth) for z in k]) if incoming_depth else np.repeat((1 / lam)[:, None], 4, axis=1)
        cross = curlrow * raw.conj() * fine_variance
        coeff = np.einsum('ai,ij->aj', cross, precision)
        h = np.fft.ifftn(coeff.reshape(shape + (4,)), axes=(0, 1, 2, 3))
        h *= np.exp(1j * np.einsum('...i,i->...', eps, p) / b)[..., None]
        symbols[x] = h
        if depth == 1:
            (m, q) = haar.cell_operators(p, theta / 4)
            m = m[np.ix_(haar.free, haar.free)]
            q = q[:, haar.free]
            if incoming_depth:
                prior = np.array([cc.precision_from_variances(z, vv) for (z, vv) in zip(k, fine_variance)])
                m = cc.alias_matrix(p, prior)[np.ix_(haar.free, haar.free)]
            r = np.linalg.solve(m + alpha * q.conj().T @ q, alpha * q.conj().T)
            for a in range(16):
                expected = covariant_fine_row(p, a, theta / 2) @ r
                checks['one_step_reference'] = max(checks['one_step_reference'], float(abs(expected - h[tuple(haar.bits[a])]).max()))
        if depth == 2 and incoming_depth == 0 and (x in [(1, 1, 0, 1), (1, 0, 0, 0), (1, 1, 1, 1)]):
            checks['two_step_reference'] = max(checks['two_step_reference'], float(abs(direct_two_step(p, alpha, theta) - h).max()))
    kernel = np.fft.fftn(symbols, axes=(0, 1, 2, 3)) / side ** 4
    checks['kernel_imaginary'] = float(abs(kernel.imag).max())
    return (symbols, kernel, checks)

def curvature_extension_bound(side, depth, symbols, theta):
    """A finite Hodge/Bianchi extension. Its L1 norm bounds every physical coarse curl on this torus."""
    b = 2 ** depth
    planes = list(itertools.combinations(range(4), 2))
    ex = np.empty((side,) * 4 + (b,) * 4 + (6,), complex)
    eps = np.array(list(itertools.product(range(b), repeat=4))).reshape((b,) * 4 + (4,))
    frame = np.exp(-1j * np.einsum('...i,i->...', eps, theta) / b)[..., None]
    residual = 0.0
    for x in itertools.product(range(side), repeat=4):
        angle = np.remainder(2 * np.pi * np.array(x) / side + theta
                             + np.pi, 2 * np.pi) - np.pi
        d = np.expm1(1j * angle)
        lam = np.vdot(d, d).real
        c = np.zeros((6, 4), complex)
        for (a, (mu, nu)) in enumerate(planes):
            c[a, mu] = -d[nu]
            c[a, nu] = d[mu]
        if lam > 0:
            ex[x] = np.einsum('...i,ai->...a', symbols[x], c.conj()) / lam
            ex[x] += frame * (np.eye(6)[0] - c[0] @ c.conj().T / lam) / b ** 2
        else:
            ex[x] = frame * np.eye(6)[0] / b ** 2
        residual = max(residual, float(abs(np.einsum('...a,ai->...i', ex[x], c) - symbols[x]).max()))
    k = np.fft.fftn(ex, axes=(0, 1, 2, 3)) / side ** 4
    bounds = abs(k).sum(axis=(0, 1, 2, 3, 8)) * b ** 2
    return {'scaled_extension_l1_max_all_fine_positions': float(bounds.max()), 'maximizing_position': [int(i) for i in np.unravel_index(np.argmax(bounds), bounds.shape)], 'physical_reconstruction_residual': residual, 'extension_kernel_imaginary': float(abs(k.imag).max())}

def neutral_curvature_lp(side, kernel, epsilon):
    """Finite neutral physical-curl LP; the gauge and harmonic removals preserve all curls."""
    (sites, curl, divergence, fixed) = cc.coarse_constraints(side)
    count = side ** 4
    row = kernel[(slice(None),) * 4 + tuple(epsilon) + (slice(None),)].real.reshape(-1)
    active = np.array([i for i in range(4 * count) if i not in fixed])
    inequalities = vstack([curl[:, active], -curl[:, active]]).tocsr()
    opt = linprog(-row[active], A_ub=inequalities, b_ub=np.ones(12 * count), bounds=[(None, None)] * len(active), method='highs', options={'primal_feasibility_tolerance': 1e-09, 'dual_feasibility_tolerance': 1e-09})
    if not opt.success:
        return {'epsilon': list(epsilon), 'success': False, 'message': opt.message}
    a = np.zeros(4 * count)
    a[active] = opt.x
    return {'epsilon': list(epsilon), 'success': True, 'physical_gain': float(row @ a), 'coarse_curl_max': float(abs(curl @ a).max()), 'dual_gap': float(abs(opt.fun - np.sum(opt.ineqlin.marginals))), 'dual_residual': float(abs(-row[active] - inequalities.T @ opt.ineqlin.marginals).max()), 'gauge_residual': float(abs(a[fixed]).max())}


def charged_curvature_constraints(side, theta, polygon):
    """An inscribed-polygon restriction of the physical charged disk norm."""
    if polygon < 4 or polygon % 2:
        raise ValueError('polygon must be an even integer at least four')
    curl, gradient = cc.covariant_coarse_operators(side, theta)
    real = hstack([curl.real, -curl.imag], format='csr')
    imag = hstack([curl.imag, curl.real], format='csr')
    angles = (2 * np.arange(polygon) + 1) * np.pi / polygon
    inequalities = vstack([np.cos(a) * real + np.sin(a) * imag
                          for a in angles], format='csr')
    radius = np.cos(np.pi / polygon)
    rhs = np.full(inequalities.shape[0], radius)
    divergence = gradient.conj().T
    equalities = vstack([
        hstack([divergence.real, -divergence.imag]),
        hstack([divergence.imag, divergence.real])], format='csr')
    return curl, gradient, divergence, inequalities, rhs, equalities


def charged_curvature_lp(side, kernel, symbols, epsilon, theta, polygon=16,
                         context=None, witness=None):
    """Optimize a charged component with its actual two-color curvature norm.

    If v is the exact inscribed-polygon optimum, the disk optimum M obeys
    v <= M <= v/cos(pi/polygon). The second inequality follows by scaling
    every disk-feasible field by cos(pi/polygon). Global color rotation
    identifies the disk maximum of a component with that of its modulus.
    The reported numerical bounds do not certify the LP or Fourier errors.
    """
    if polygon < 4 or polygon % 2:
        raise ValueError('polygon must be an even integer at least four')
    if context is None:
        context = charged_curvature_constraints(side, theta, polygon)
    curl, gradient, divergence, inequalities, rhs, equalities = context
    count = side**4
    weight = kernel[(slice(None),) * 4 + tuple(epsilon) +
                    (slice(None),)].reshape(-1)
    row = np.r_[weight.real, -weight.imag]
    opt = linprog(-row, A_ub=inequalities, b_ub=rhs,
                  A_eq=equalities, b_eq=np.zeros(equalities.shape[0]),
                  bounds=[(None, None)] * (8 * count), method='highs-ipm',
                  options={'primal_feasibility_tolerance': 1e-9,
                           'dual_feasibility_tolerance': 1e-9})
    if not opt.success:
        return {'epsilon': list(epsilon), 'success': False, 'message': opt.message}
    field = opt.x[:4 * count] + 1j * opt.x[4 * count:]
    field /= max(1., float(abs(curl @ field).max())) * (1 + 1e-8)
    value = weight @ field
    transformed = np.fft.fftn(field.reshape((side,) * 4 + (4,)),
                             axes=(0, 1, 2, 3))
    direct = np.sum(symbols[(slice(None),) * 4 + tuple(epsilon) +
                           (slice(None),)] * transformed) / count
    residual = (-row - inequalities.T @ opt.ineqlin.marginals -
                equalities.T @ opt.eqlin.marginals)
    cg = curl @ gradient
    result = {
        'epsilon': list(epsilon), 'success': True,
        'physical_gain_feasible': float(abs(value)),
        'physical_component_feasible': float(value.real),
        'physical_gain_polytope': float(-opt.fun),
        'physical_gain_disk_upper_numeric': float(-np.sum(opt.ineqlin.marginals)),
        'inscribed_polygon_sides': polygon,
        'coarse_curl_max': float(abs(curl @ field).max()),
        'equal_threshold_margin': float(.5 - abs(value)),
        'sqrt2_envelope_margin': float(.5 - np.sqrt(2) * abs(value)),
        'dual_gap': float(abs(opt.fun - rhs @ opt.ineqlin.marginals)),
        'dual_residual': float(abs(residual).max()),
        'coulomb_residual': float(abs(divergence @ field).max()),
        'curl_gradient_residual': float(abs(cg.data).max()) if cg.nnz else 0.,
        'response_gradient_residual': float(abs(weight @ gradient).max()),
        'physical_fft_residual': float(abs(direct - value)),
        'roundoff_bound': 'Not certified'}
    if witness is not None:
        np.savez_compressed(witness, coarse_field=field, side=side,
                            theta=np.asarray(theta), epsilon=np.asarray(epsilon))
        result['witness_file'] = witness.name
        result['witness_sha256'] = hashlib.sha256(witness.read_bytes()).hexdigest()
    return result


def calculate_bridge(side, depth, out, theta=None, no_lp=False, incoming_depth=0,
                     arrays=None, charged_lp=False, lp_polygon=16,
                     lp_all_positions=False):
    """Compute one finite diagnostic and retain the scope, source hashes and residuals."""
    theta = np.zeros(4) if theta is None else np.array(theta)
    started = time.monotonic()
    (symbols, kernel, checks) = bridge_symbol(side, depth, theta=theta, incoming_depth=incoming_depth)
    assert checks.get('one_step_reference', 0) < 1e-10 and checks.get('two_step_reference', 0) < 1e-10, checks
    assert checks.get('zero_mode_reference', 0) < 1e-10, checks
    assert checks['ward'] < 1e-10, checks
    if not np.any(theta):
        assert checks['kernel_imaginary'] < 1e-10, checks
    b = 2 ** depth
    extension = curvature_extension_bound(side, depth, symbols, theta)
    assert extension['physical_reconstruction_residual'] * b ** 2 < 1e-09, extension
    samples = list(dict.fromkeys([(0,) * 4, (0, b // 2, 0, 0), (b // 2, 0, 0, 0), (b // 2,) * 4, (b - 1,) * 4, (b // 2 - 1, b // 2, 0, 0), (0, b - 1, 0, 0), tuple(extension['maximizing_position'])]))
    rows = []
    if lp_all_positions:
        samples = list(itertools.product(range(b), repeat=4))
    context = (charged_curvature_constraints(side, theta, lp_polygon)
               if charged_lp and not no_lp else None)
    selected = [] if no_lp or (np.any(theta) and not charged_lp) else samples
    for number, epsilon in enumerate(selected):
        witness = (arrays.with_name(arrays.stem + f'-charged-{number}.npz')
                   if arrays is not None and charged_lp else None)
        if charged_lp:
            row = charged_curvature_lp(side, kernel, symbols, epsilon, theta,
                                      lp_polygon, context, witness)
        else:
            row = neutral_curvature_lp(side, kernel, epsilon)
        if row.get('success'):
            gain = row['physical_gain_feasible' if charged_lp else 'physical_gain']
            row['scaled_physical_gain'] = 4 ** depth * gain
        if not row['success']:
            raise RuntimeError(row['message'])
        rows.append(row)
    z = {
        'utc': datetime.now(timezone.utc).isoformat(),
        'side': side, 'depth': depth, 'incoming_reference_depth': incoming_depth,
        'penalty_every_step': 4.0,
        'scope': 'Finite Maxwell Gaussian bridge from level j to j+r, '
                 'with the complete propagator, gauge projection and all aliases. '
                 'No nonlinear Haar, uniform volume/depth or current-law reserve theorem.',
        'charged_coarse_connection_phase': theta.tolist(),
        'script_sha256': hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
        'source_sha256': {
            name: hashlib.sha256((public / name).read_bytes()).hexdigest()
            for name in ['averaged_conditional_centers.py',
                         'averaged_haar_importance.py',
                         'averaged_nonlinear_diagnostic.py']},
        'numpy': np.__version__, 'scipy': scipy.__version__,
        'python': platform.python_version(), 'roundoff_bound': 'Not certified',
        'checks': checks, 'rows': rows, 'charged_lp': charged_lp,
        'seconds': time.monotonic() - started, 'extension': extension}
    if out is not None:
        out.write_text(json.dumps(z, indent=2) + '\n')
    if arrays is not None:
        np.savez_compressed(arrays, symbol=symbols, kernel=kernel)
    return z


def run_suite(output):
    """Finite checks, including resonances, staged solves and conjugate colours."""
    cases = []
    specifications = [(3, r, 0, None) for r in range(1, 5)]
    specifications += [(4, r, 0, None) for r in range(1, 4)]
    phase = np.array([np.pi / 6, 0, 0, 0])
    specifications += [(3, 1, 0, phase), (3, 2, 0, phase),
                       (3, 1, 4, phase)]
    for side, depth, incoming, theta in specifications:
        case = calculate_bridge(side, depth, None, theta=theta,
                                incoming_depth=incoming)
        cases.append(case)
        print(json.dumps({'side': side, 'depth': depth, 'incoming': incoming,
                          'checks': case['checks']}), flush=True)

    neutral, _, _ = bridge_symbol(3, 1)
    theta = np.array([2 * np.pi / 3, 0, 0, 0])
    resonant, _, resonance_checks = bridge_symbol(3, 1, theta=theta)
    eps = haar.bits.reshape((2,) * 4 + (4,))
    frame = np.exp(-1j * np.einsum('...i,i->...', eps, theta) / 2)[..., None]
    shift_error = float(abs(resonant - frame * np.roll(neutral, -1, axis=0)).max())
    _, positive, _ = bridge_symbol(3, 1, theta=phase)
    _, negative, _ = bridge_symbol(3, 1, theta=-phase)
    conjugation_error = float(abs(negative - positive.conj()).max())
    zero_two_step = float(abs(direct_two_step(np.zeros(4), 4, np.zeros(4))).max())
    assert shift_error < 1e-10 and conjugation_error < 1e-10
    assert zero_two_step < 1e-10 and resonance_checks['zero_mode_reference'] < 1e-10
    result = {
        'utc': datetime.now(timezone.utc).isoformat(),
        'scope': 'Finite floating-point Gaussian checks only. No certified '
                 'roundoff, volume/depth-uniform or nonlinear statement.',
        'script_sha256': hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
        'cases': cases,
        'additional_checks': {
            'resonance': resonance_checks,
            'holonomy_frequency_shift': shift_error,
            'charged_conjugate_pair': conjugation_error,
            'two_step_zero_curvature_harmonic': zero_two_step}}
    output.write_text(json.dumps(result, indent=2) + '\n')


if __name__ == '__main__':
    p = argparse.ArgumentParser()
    p.add_argument('--side', type=int, default=3)
    p.add_argument('--depth', type=int, default=1)
    p.add_argument('--theta', type=float, nargs=4, default=None)
    p.add_argument('--no-lp', action='store_true')
    p.add_argument('--incoming-depth', type=int, default=0)
    p.add_argument('--output', type=Path, required=True)
    p.add_argument('--arrays', type=Path)
    p.add_argument('--suite', action='store_true')
    p.add_argument('--charged-lp', action='store_true')
    p.add_argument('--lp-polygon', type=int, default=16)
    p.add_argument('--lp-all-positions', action='store_true')
    a = p.parse_args()
    if a.side < 3 or a.depth < 1 or a.incoming_depth < 0:
        p.error('side>=3, depth>=1 and incoming-depth>=0 are required')
    if a.lp_polygon < 4 or a.lp_polygon % 2:
        p.error('lp-polygon must be an even integer at least four')
    if a.suite:
        run_suite(a.output)
    else:
        result = calculate_bridge(a.side, a.depth, a.output, a.theta,
                                  a.no_lp, a.incoming_depth, a.arrays,
                                  a.charged_lp, a.lp_polygon, a.lp_all_positions)
        print(json.dumps({k: result[k] for k in
                          ['side', 'depth', 'checks', 'extension', 'seconds']}),
              flush=True)
