#!/usr/bin/env python3
"""Quadratic fluctuation test for ordered two-link SU(2) blocking.

The four-dimensional Maxwell action is the exact quadratic model at the
trivial Wilson background, one Lie-algebra color at a time.  Q retains the
two-edge path from each even vertex.  This is not a block average or a test
of a mass gap for the whole Maxwell field.  All spectral results below are
floating-point diagnostics, not uniform certificates.

The comparison-matrix mode instead uses Python integers to test one
absolute-value comparison matrix in the rooted coordinate gauge. Its
negative quadratic form is an exact computation, not a Lean certificate.

Example: python3 maxwell_block_gap_diagnostic.py --grid 4 --random 64
"""
import argparse
import itertools
import json
import math
import platform
from collections import defaultdict

import numpy as np
import scipy
from scipy.linalg import null_space, eigh

D = 4
SITES = 2**D
PAIRS = list(itertools.combinations(range(D), 2))


def symbols(k):
    """Cell-Bloch symbols; k is momentum on the coarse lattice."""
    k = np.asarray(k, dtype=float)
    shift = []
    for mu in range(D):
        t = np.zeros((SITES, SITES), complex)
        for b in range(SITES):
            t[b, b ^ (1 << mu)] = np.exp(1j*k[mu]) if b & (1 << mu) else 1
        shift.append(t)
    grad = np.zeros((D*SITES, SITES), complex)
    curl = np.zeros((len(PAIRS)*SITES, D*SITES), complex)
    q = np.zeros((D, D*SITES), complex)
    for b in range(SITES):
        for mu in range(D):
            grad[D*b+mu] = shift[mu][b] - np.eye(SITES)[b]
        for j, (mu, nu) in enumerate(PAIRS):
            row = len(PAIRS)*b+j
            for a in range(SITES):
                curl[row, D*a+nu] += shift[mu][b, a] - (b == a)
                curl[row, D*a+mu] -= shift[nu][b, a] - (b == a)
    for mu in range(D):
        q[mu, mu] = 1
        q[mu, D*(1 << mu)+mu] = 1
    return q, grad, curl


def inspect_momentum(k):
    q, grad, curl = symbols(k)
    # Every fiber-preserving gradient has a representative with phi(0)=0.
    # This basis remains nonsingular even at zero coarse momentum.
    gauge = grad[:, 1:]
    physical = null_space(np.vstack([q, gauge.conj().T]), rcond=1.e-12)
    if physical.shape != (64, 45):
        raise ArithmeticError(f"Wrong physical sector dimension: {physical.shape}")
    cp = curl @ physical
    h = cp.conj().T @ cp
    values, vectors = eigh(h)
    v = vectors[:, 0]
    covariance = physical @ np.linalg.solve(h, physical.conj().T)
    return {
        'k': np.asarray(k).tolist(),
        'physical_dimension': physical.shape[1],
        'gauge_dimension': int(np.linalg.matrix_rank(gauge, tol=1.e-12)),
        'min_eigenvalue': float(values[0]),
        'max_eigenvalue': float(values[-1]),
        'eigenpair_residual': float(np.linalg.norm(h @ v-values[0]*v)),
        'orthogonality_error': float(np.linalg.norm(physical.conj().T @ physical-np.eye(45))),
        'q_physical_residual': float(np.linalg.norm(q @ physical)),
        'gauge_physical_residual': float(np.linalg.norm(gauge.conj().T @ physical)),
        'q_gauge_residual': float(np.linalg.norm(q @ gauge)),
        'curl_gradient_residual': float(np.linalg.norm(curl @ grad)),
        'inverse_residual': float(np.linalg.norm(h @ (physical.conj().T @ covariance @ physical)-np.eye(45))),
        'conditional_curvature_variance_01_at_origin': float((curl @ covariance @ curl.conj().T)[0, 0].real),
    }


def qmul(a, b):
    return np.r_[a[0]*b[0]-a[1:] @ b[1:], a[0]*b[1:]+b[0]*a[1:]+np.cross(a[1:], b[1:])]


def qexp(a):
    t = np.linalg.norm(a)
    return np.r_[math.cos(t), np.sinc(t/np.pi)*a]


def linearization_checks():
    rng = np.random.default_rng(10426)
    a = rng.normal(size=(4, 3))
    curl = a[0]+a[1]-a[2]-a[3]
    out = []
    for eps in [1.e-1, 3.e-2, 1.e-2, 3.e-3, 1.e-3, 3.e-4, 1.e-4]:
        u = [qexp(eps*v) for v in a]
        pair = qmul(u[0], u[1])
        hol = qmul(qmul(qmul(u[0], u[1]), qexp(-eps*a[2])), qexp(-eps*a[3]))
        # Stable exact identity for unit quaternions: 1-Re(tr U)/2 = |U-1|^2/2.
        potential = .5*np.sum((hol-np.array([1., 0., 0., 0.]))**2)
        out.append({'epsilon': eps,
                    'block_derivative_error': float(np.linalg.norm(pair[1:]/eps-a[0]-a[1])),
                    'holonomy_derivative_error': float(np.linalg.norm(hol[1:]/eps-curl)),
                    'wilson_quadratic_ratio': float(potential/eps**2),
                    'wilson_quadratic_target': float(.5*curl @ curl),
                    'unitarity_error': float(abs(hol @ hol-1))})
    return out


def run(grid, random):
    rows = []
    for mode in itertools.product(range(grid), repeat=D):
        row = inspect_momentum(2*np.pi*np.array(mode)/grid)
        row['source'] = f'full coarse torus grid side {grid}'
        rows.append(row)
    for size in [3, 4, 8, 16, 32, 64, 128, 256, 1024, 4096, 65536, 10**8]:
        for direction in [np.array([1, 0, 0, 0]), np.ones(4), np.array([1, 2, 3, 5])]:
            row = inspect_momentum(2*np.pi*direction/size)
            row['source'] = f'low momentum, coarse side {size}'
            rows.append(row)
    rng = np.random.default_rng(1042026)
    for k in rng.uniform(-np.pi, np.pi, size=(random, D)):
        row = inspect_momentum(k)
        row['source'] = 'seeded continuous momentum sample'
        rows.append(row)
    residual_keys = [k for k in rows[0] if k.endswith('residual') or k.endswith('error')]
    return {'model': '4D Maxwell quadratic action on ker Q modulo fiber-preserving gradients; one real color',
            'scope': 'trivial background; diagnostic sampling only; not a nonlinear Wilson or uniform spectral theorem',
            'normalization': 'energy=sum_(x,mu<nu) curl(A)^2; fine-link norm=sum_(x,mu) |A|^2; action beta*energy/2 per color',
            'versions': {'python': platform.python_version(), 'numpy': np.__version__, 'scipy': scipy.__version__},
            'sample_count': len(rows),
            'minimum_sampled_eigenvalue': min(r['min_eigenvalue'] for r in rows),
            'worst_residuals': {k: max(r[k] for r in rows) for k in residual_keys},
            'linearization': linearization_checks(), 'momenta': rows}



def spatial_diagnostic(grid):
    """Curvature covariance of the same physical Gaussian, by a full Bloch grid.

    This checks the local-operator spectral-projection identity independently of
    a gauge choice.  The discrete Fourier transform includes every
    momentum of the specified finite torus; roundoff and finite-volume effects
    remain numerical diagnostics, not a proof of decay at arbitrary volume.
    """
    kernels = np.empty((grid,)*D + (len(PAIRS)*SITES,), complex)
    residuals = {name: 0. for name in [
        'projection_identity', 'projection_idempotence', 'hermiticity',
        'local_pair_projection', 'negative_spectrum', 'rank_error']}
    smallest_positive = math.inf
    largest = 0.
    for mode in itertools.product(range(grid), repeat=D):
        q, grad, curl = symbols(2*np.pi*np.asarray(mode)/grid)
        p = np.eye(D*SITES)-q.conj().T @ q/2
        t = curl @ p @ curl.conj().T
        values, vectors = eigh(t)
        nonzero = values > 1.e-10
        if np.count_nonzero(nonzero) != 45:
            raise ArithmeticError('Unexpected curvature rank')
        projection = vectors[:, nonzero] @ vectors[:, nonzero].conj().T
        physical = null_space(np.vstack([q, grad[:, 1:].conj().T]), rcond=1.e-12)
        c = curl @ physical
        k = c @ np.linalg.solve(c.conj().T @ c, c.conj().T)
        kernels[mode] = k[0]
        checks = {
            'projection_identity': np.linalg.norm(k-projection),
            'projection_idempotence': np.linalg.norm(k @ k-k),
            'hermiticity': np.linalg.norm(k-k.conj().T),
            'local_pair_projection': np.linalg.norm(p @ p-p),
            'negative_spectrum': max(0., -values[0]),
            'rank_error': abs(np.trace(k).real-45)}
        for name, value in checks.items():
            residuals[name] = max(residuals[name], float(value))
        smallest_positive = min(smallest_positive, float(values[nonzero][0]))
        largest = max(largest, float(values[-1]))
    # Row at the origin, column in cell x: coefficient of exp(+i*k*x).
    position = np.fft.fftn(kernels, axes=tuple(range(D)))/grid**D
    shells = {}
    for cell in itertools.product(range(grid), repeat=D):
        for parity in range(SITES):
            coords = 2*np.asarray(cell)+np.array([(parity >> mu) & 1 for mu in range(D)])
            distance = int(np.max(np.minimum(coords, 2*grid-coords)))
            vals = np.abs(position[cell][len(PAIRS)*parity:len(PAIRS)*(parity+1)])
            row = shells.setdefault(distance, {'count': 0, 'max_abs_curvature': 0.,
                                                'sum_abs_curvature': 0., 'sum_energy_covariance': 0.})
            row['count'] += len(PAIRS)
            row['max_abs_curvature'] = max(row['max_abs_curvature'], float(vals.max()))
            row['sum_abs_curvature'] += float(vals.sum())
            row['sum_energy_covariance'] += float(1.5*(vals**2).sum())
    return {'coarse_side': grid, 'fine_side': 2*grid,
            'normalization': 'beta=1 curvature covariance; beta/2 centered three-color square has covariance (3/2)*K_1^2',
            'scope': 'full finite Fourier grid, floating point only; no nonlinear Wilson comparison',
            'versions': {'python': platform.python_version(), 'numpy': np.__version__, 'scipy': scipy.__version__},
            'local_operator_nonzero_spectrum': [smallest_positive, largest],
            'worst_residuals': residuals,
            'position_imaginary_residual': float(np.max(np.abs(position.imag))),
            'curvature_variance_origin': float(position[(0,)*D][0].real),
            'normalized_energy_variance_origin': float(1.5*position[(0,)*D][0].real**2),
            'shells_sup_circle_distance': shells}

def rooted_comparison_diagnostic(side):
    """Exact all-ones test for diag(H)-|H_off| on the rooted Maxwell fiber.

    Paired links have even transverse coordinates. Tree links have even
    direction coordinate and even later coordinates, matching IsTree in
    WilsonBlockGauge. Every retained coordinate is an actual co-tree link.
    """
    sites = list(itertools.product(range(side), repeat=D))
    indices = {}
    for x in sites:
        for mu in range(D):
            paired = all(x[nu] % 2 == 0 for nu in range(D) if nu != mu)
            tree = x[mu] % 2 == 0 and all(x[nu] % 2 == 0 for nu in range(mu + 1, D))
            if not paired and not tree:
                indices[x, mu] = len(indices)
    hessian = defaultdict(int)
    for x in sites:
        for mu, nu in PAIRS:
            x_mu, x_nu = list(x), list(x)
            x_mu[mu] = (x_mu[mu] + 1) % side
            x_nu[nu] = (x_nu[nu] + 1) % side
            boundary = [((x, mu), 1), ((tuple(x_mu), nu), 1),
                        ((tuple(x_nu), mu), -1), ((x, nu), -1)]
            terms = [(indices[link], sign) for link, sign in boundary if link in indices]
            for i, a in terms:
                for j, b in terms:
                    hessian[i, j] += a*b
    count = len(indices)
    assert count == 45*(side//2)**4
    assert all(hessian[i, i] == 6 for i in range(count))
    assert all(hessian[j, i] == value for (i, j), value in list(hessian.items()))
    trace = sum(hessian[i, i] for i in range(count))
    off_sum = sum(abs(value) for (i, j), value in hessian.items() if i != j)
    return {
        'model': '4D rooted identity-fiber Maxwell form, one real color',
        'scope': 'this absolute comparison matrix only; no exclusion of other comparisons or gauges',
        'arithmetic': 'Python integers; exact computation, not a Lean certificate',
        'fine_side': side, 'coarse_side': side//2, 'co_tree_coordinates': count,
        'quadratic_action': 'sum_p curl(A)_p^2; Wilson leading energy is beta/2 times this form',
        'comparison_matrix': 'diag(H)-abs(H_off), where H=curl^T curl',
        'test_vector': 'all coordinates equal to one',
        'diagonal_trace': trace, 'off_diagonal_absolute_sum': off_sum,
        'comparison_quadratic_form': trace-off_sum,
        'positive_definiteness_excluded': trace-off_sum <= 0,
    }


def path_depth_diagnostic(depths):
    """Sparse exact lifts of a fixed physical coarse mode through path blocks.

    Only direction-zero links are nonzero, and they are independent of x0.
    Three-dimensional arrays therefore encode the full four-dimensional field.
    Integer curl counts and block identities are exact finite computations;
    trigonometric Wilson actions and matrix residuals use floating point.
    This does not numerically integrate a generated density or test a cutoff
    trajectory. The comparison with spatial averaging concerns its linearization.
    """
    coarse_side = 6
    profile = np.zeros((coarse_side,)*3, dtype=np.int64)
    profile[1, 0, 0], profile[5, 0, 0] = 1, -1
    assert int(profile.sum()) == 0
    assert not profile[::2, ::2, ::2].any()
    rows = []
    for depth in depths:
        length = 2**depth
        side = length*coarse_side
        sparse = np.zeros((side,)*3, dtype=np.int64)
        sparse[::length, ::length, ::length] = profile
        differences = [np.roll(sparse, -1, axis=mu)-sparse for mu in range(3)]
        curl_count = sum(int(np.sum(diff*diff)) for diff in differences)
        assert curl_count == 12
        assert int(np.sum(sparse*sparse)) == 2
        assert int(sparse.sum()) == 0
        for angle in [0.1, 0.25, 1.0]:
            fine = (angle/length)*sparse
            direct = length*fine[::length, ::length, ::length]
            staged = fine
            for _ in range(depth):
                staged = 2*staged[::2, ::2, ::2]
            # Average all transverse translates of the length-L path.
            averaged = length*fine.reshape(
                coarse_side, length, coarse_side, length, coarse_side, length
            ).mean(axis=(1, 3, 5))
            coarse_mass = coarse_side*angle**2*int(np.sum(profile*profile))
            energy = side*(angle/length)**2*curl_count
            action = side*sum(float(np.sum(2*np.sin(angle*diff/(2*length))**2))
                              for diff in differences)
            action_formula = 144*length*math.sin(angle/(2*length))**2
            rotation = lambda t: np.array([[math.cos(t), math.sin(t)],
                                          [-math.sin(t), math.cos(t)]])
            residuals = {
                'direct_block': float(np.max(np.abs(direct-angle*profile))),
                'staged_block': float(np.max(np.abs(staged-direct))),
                'averaged_block': float(np.max(np.abs(averaged-angle*profile/length**3))),
                'cartan_group_block': float(np.linalg.norm(
                    np.linalg.matrix_power(rotation(angle/length), length)-rotation(angle))),
                'wilson_action_formula': abs(action-action_formula),
            }
            assert max(residuals.values()) < 1.e-10
            assert energy <= (12/length)*coarse_mass + 1.e-12
            assert action <= (6/length)*coarse_mass + 1.e-12
            rows.append({
                'depth': depth, 'path_length': length, 'fine_side': side,
                'fine_spacing': 1/length, 'coarse_spacing': 1,
                'physical_torus_side': coarse_side, 'angle': angle,
                'integer_curl_count': curl_count,
                'coarse_link_mass': coarse_mass,
                'fine_maxwell_energy': energy,
                'fine_wilson_action': action,
                'variational_maxwell_ratio': energy/coarse_mass,
                'averaged_to_anchored_response': 1/length**3,
                'residuals': residuals,
            })
    return {
        'model': '4D SU(2) Cartan fields on side 6*2^J, fixed coarse physical side 6',
        'block': 'actual ordered path; coarse field supported on two odd transverse lines',
        'gauge': 'coarse witness: real divergence zero, zero mean, nonzero curl, next linear block zero; next actual SU(2) block identity',
        'normalization': 'Wilson potential 1-cos(theta); quadratic term beta*curl_energy/2',
        'scope': 'finite exact counts and floating-point checks, not a generated-law or uniform-gap certificate',
        'averaging_scope': 'linear average of translated paths only; no nonlinear SU(2) replacement is claimed',
        'versions': {'python': platform.python_version(), 'numpy': np.__version__},
        'rows': rows,
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--grid', type=int, default=4)
    parser.add_argument('--random', type=int, default=64)
    parser.add_argument('--spatial', action='store_true', help='check the local spectral projector and Fourier decay')
    parser.add_argument('--comparison-side', type=int, metavar='L',
                        help='test the rooted absolute comparison matrix with exact integer arithmetic')
    parser.add_argument('--path-depth', type=int, nargs='+', metavar='J',
                        help='test sparse lifts through J ordered blocks at fixed coarse physical spacing')
    args = parser.parse_args()
    if args.path_depth is not None:
        if min(args.path_depth) < 1 or args.spatial or args.comparison_side is not None:
            parser.error('path-depth values must be positive; select this mode on its own')
        print(json.dumps(path_depth_diagnostic(args.path_depth), indent=2))
        return
    if args.comparison_side is not None:
        if args.comparison_side < 6 or args.comparison_side % 2 or args.spatial:
            parser.error('comparison-side must be even and at least 6; select it without --spatial')
        print(json.dumps(rooted_comparison_diagnostic(args.comparison_side), indent=2))
        return
    if args.grid < 2 or args.random < 0:
        parser.error('grid must be at least 2 and random must be nonnegative')
    result = spatial_diagnostic(args.grid) if args.spatial else run(args.grid, args.random)
    print(json.dumps(result, indent=2))


if __name__ == '__main__':
    main()
