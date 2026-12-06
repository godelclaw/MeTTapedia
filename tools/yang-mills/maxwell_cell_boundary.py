#!/usr/bin/env python3
"""Verify finite Maxwell cell-boundary certificates using exact integers.

The zero-collar witness is also checked in MaxwellCellBoundaryData.lean.
The collar dual bound is an external rational computation, not a Lean
premise. It uses the primitive rooted mass estimate 40960 from
MaxwellAveragedGap.mass_rooted_le. Neither computation treats a nonlinear
SU(2) generated law or proves a bound uniform in volume or depth.

Requires numpy and scipy. Verification does not invoke an optimizer.
Use --search to reproduce the floating-point collar LP as a diagnostic.
Use --generated to verify the quiet-hold obstruction for the first generated
Maxwell form with python-flint. It reuses the primitive rational exterior
and verifies the exact soft Schur complement and six-link relaxation.
Use --generated-collar to check dual bounds for every central face with
two enlarged free collars. Floating-point candidates in this mode are
rounded and replayed against the enclosed full Schur operator.
"""
import argparse
import hashlib
import itertools
import json
import math
from fractions import Fraction as F
from pathlib import Path

import numpy as np
from scipy.sparse import lil_matrix, vstack

BASE = Path(__file__).resolve().parent


def operators(side=3):
    """Actual periodic curl and all sixteen translated two-link paths.

    Increasing coordinate-path gauge sets fifteen links per cell to zero;
    the remaining 49 links per coarse site are independent roots. All
    common-endpoint connectors lie in that fixed tree.
    """
    length = 2 * side
    sites = list(itertools.product(range(length), repeat=4))

    def tree(x, mu):
        return x[mu] % 2 == 0 and all(x[nu] % 2 == 0 for nu in range(mu+1, 4))

    def shift(x, mu):
        y = list(x)
        y[mu] = (y[mu]+1) % length
        return tuple(y)

    links = [(x, mu) for x in sites for mu in range(4) if not tree(x, mu)]
    col = {link: i for i, link in enumerate(links)}
    planes = list(itertools.combinations(range(4), 2))
    curl = lil_matrix((6*len(sites), len(links)), dtype=np.int64)
    for a, x in enumerate(sites):
        for b, (mu, nu) in enumerate(planes):
            for link, sign in [((x, mu), 1), ((shift(x, mu), nu), 1),
                               ((shift(x, nu), mu), -1), ((x, nu), -1)]:
                if link in col:
                    curl[6*a+b, col[link]] += sign
    coarse = list(itertools.product(range(side), repeat=4))
    block16 = lil_matrix((4*len(coarse), len(links)), dtype=np.int64)
    for a, x in enumerate(coarse):
        for mu in range(4):
            for eps in itertools.product(range(2), repeat=4):
                z = tuple(2*y+e for y, e in zip(x, eps))
                for link in [(z, mu), (shift(z, mu), mu)]:
                    if link in col:
                        block16[4*a+mu, col[link]] += 1
    curl, block16 = curl.tocsr(), block16.tocsr()
    roots = sorted(set(curl[:6].indices))
    assert len(roots) == 6
    return links, curl, block16, roots


def apply_integer(matrix, vector):
    """Sparse matrix-vector product with unbounded Python integers."""
    matrix = matrix.tocsr()
    return [sum(int(matrix.data[k])*int(vector[matrix.indices[k]])
                for k in range(matrix.indptr[i], matrix.indptr[i+1]))
            for i in range(matrix.shape[0])]


def verify(certificate):
    links, curl, block16, roots = operators()
    denominator = int(certificate['denominator'])
    assert denominator > 0
    field = [0]*len(links)
    col = {link: i for i, link in enumerate(links)}
    for row in certificate['field']:
        link = (tuple(row['link'][0]), row['link'][1])
        assert col[link] == row['index']
        assert field[col[link]] == 0
        field[col[link]] = int(row['numerator'])
    cv, qv = apply_integer(curl, field), apply_integer(block16, field)
    h64 = (64*(curl.T @ curl)+block16.T @ block16).tocsr()
    force = apply_integer(h64, field)
    assert all(force[i] == 0 for i in roots)
    assert 8*cv[0] == 9*denominator
    assert all(32*abs(x) <= 15*denominator for x in cv[6:])
    assert all(2*abs(x) <= 15*denominator for x in qv)
    fixture_links = {i for i, value in enumerate(field) if value}
    assert set(roots) <= fixture_links
    assert len(fixture_links) == 46
    assert all(all(x in [5, 0, 1] for x in links[i][0]) for i in fixture_links)

    # The integrated collar consists of free links with origins in [-1,2]^4.
    selected = [i for i, (x, mu) in enumerate(links)
                if all(t in [5, 0, 1, 2] for t in x)]
    assert selected == certificate['selected_indices']
    assert set(roots) <= set(selected)
    rows = curl.shape[0]-6+block16.shape[0]
    omega = [0]*(2*rows)
    for i, weight in certificate['inequality_dual']:
        assert 0 <= i < len(omega) and weight >= 0 and omega[i] == 0
        omega[i] = int(weight)
    nu = certificate['equality_dual']
    assert len(nu) == len(selected)
    scale = int(certificate['dual_denominator'])
    assert scale > 0
    residual = [64*scale*x for x in curl.getrow(0).toarray().ravel()]
    residual = [int(x) for x in residual]
    signed = [omega[i]-omega[i+rows] for i in range(rows)]

    def subtract(matrix, weights, factor):
        matrix = matrix.tocsr()
        for i, w in enumerate(weights):
            if w:
                for k in range(matrix.indptr[i], matrix.indptr[i+1]):
                    residual[matrix.indices[k]] -= factor*int(matrix.data[k])*int(w)

    subtract(curl[6:], signed[:curl.shape[0]-6], 64)
    subtract(block16, signed[curl.shape[0]-6:], 4)
    subtract(h64[selected], nu, 1)
    cap = F(15, 32)
    # Outside selected, every incident curl is constrained; the Q-column
    # sum is <=1/8. Thus |(H A)_i| <= (6+4/8)*cap <=7*cap.
    # H >= I/40960 in tree gauge implies ||A||_infty <=40960*7*cap*sqrt(N).
    assert math.isqrt(len(links))**2 == len(links)
    assert all(len(curl[:, i].indices) <= 6 for i in range(len(links)))
    assert max(np.asarray(block16.sum(axis=0)).ravel()) <= 2
    outside = sorted(set(range(len(links)))-set(selected))
    assert curl[:6, outside].nnz == 0
    field_bound = 40960*7*cap*math.isqrt(len(links))
    residual_l1 = F(sum(abs(x) for x in residual), 64*scale)
    dual_value = cap*F(sum(omega), scale)
    upper = dual_value+field_bound*residual_l1
    assert upper < F(1, 2)
    return dict(status='EXACT_RATIONAL_PASS', coarse_side=3, fine_side=6,
                alpha=4, root_count=len(links), zero_collar_roots=len(roots),
                collar_roots=len(selected), central_curl='9/8',
                other_cell_curvature_cap='15/32', kernel_mismatch_cap='15/32',
                stationarity_residual='0', dual_value=str(dual_value),
                fixture_nonzero_root_count=len(fixture_links), fixture_support_radius=1,
                dual_residual_l1=str(residual_l1), field_sup_bound=str(field_bound),
                collar_upper=str(upper), collar_upper_decimal=float(upper),
                qualification='Finite primitive Gaussian reference only. The collar certificate is external to Lean; no nonlinear or volume-uniform bound follows.')


def generated_modes(length):
    """Exact-phase enclosures of the first generated Maxwell symbol."""
    from averaged_gaussian_diagnostic import adj, cell_operators, eye, phase

    modes = np.empty((length,)*4+(4, 4), dtype=object)
    for k in itertools.product(range(length), repeat=4):
        m, q = cell_operators(tuple(F(2*i, length) for i in k), [F(0)]*4)
        h = m+4*(adj(q)*q)
        symbol = 4*eye(4)-16*(q*h.solve(adj(q), algorithm='precond'))
        for mu, nu in itertools.product(range(4), repeat=2):
            modes[k+(mu, nu)] = symbol[mu, nu]
    return modes


def fourier_enclosure(values, inverse):
    from averaged_gaussian_diagnostic import phase

    length = values.shape[0]
    sign = 1 if inverse else -1
    scale = length if inverse else 1
    phases = [[phase(F(2*sign*x*y, length))/scale for y in range(length)]
              for x in range(length)]
    for axis in range(4):
        lanes = np.moveaxis(values, axis, 0)
        rebuilt = np.empty_like(lanes)
        for x in range(length):
            rebuilt[x] = sum(lanes[y]*phases[x][y] for y in range(length))
        values = np.moveaxis(rebuilt, 0, axis)
    return values


def verify_generated(certificate):
    """Enclose the first generated stationary filling of the same exterior."""
    from flint import acb, acb_mat, arb, ctx, fmpq

    links, curl, block16, roots = operators()
    length = 6
    bits = 128
    with ctx.workprec(bits):
        kernel = fourier_enclosure(generated_modes(length), inverse=True)
        assert all(z.imag.contains(0) for z in kernel.flat)

        softness = (block16.T @ block16).tocsr()
        denominator = int(certificate['denominator'])
        nonzero = {row['index']: arb(fmpq(int(row['numerator']), denominator))
                   for row in certificate['field']}
        field = [nonzero.get(i, arb(0)) for i in range(len(links))]

        def incoming(i, j):
            x, mu = links[i]
            y, nu = links[j]
            delta = tuple((a-b) % length for a, b in zip(x, y))
            return kernel[delta+(mu, nu)].real

        def row(matrix, i):
            return sum(int(matrix.data[k])*field[matrix.indices[k]]
                       for k in range(matrix.indptr[i], matrix.indptr[i+1]))

        regional = acb_mat([[acb(incoming(i, j) + fmpq(int(softness[i, j]), 64))
                             for j in roots] for i in roots])
        for n in range(1, len(roots)+1):
            det = acb_mat([[regional[i, j] for j in range(n)] for i in range(n)]).det()
            assert det.real > 0 and det.imag.contains(0)
        force = acb_mat([[acb(sum(incoming(i, j)*x for j, x in nonzero.items())
                              + row(softness, i)/64)] for i in roots])
        step = regional.solve(-force, algorithm='precond')
        for k, i in enumerate(roots):
            assert step[k, 0].imag.contains(0)
            field[i] += step[k, 0].real
        central = row(curl, 0)
        assert arb(fmpq(21, 20)) < central < arb(fmpq(11, 10))
        assert all(abs(row(curl, i)) < arb(fmpq(12, 25))
                   for i in range(6, curl.shape[0]))
        assert all(abs(row(block16, i)/16) < arb(fmpq(7, 25))
                   for i in range(block16.shape[0]))
        return dict(status='INTERVAL_PASS', precision_bits=bits, incoming_modes=length**4,
                    central_curl_interval=str(central),
                    certified_central_bounds=['21/20', '11/10'],
                    certified_other_cell_cap='12/25', certified_kernel_mismatch_cap='7/25',
                    qualification='First generated Maxwell form, fixed exterior, six free links. The nonlinear transfer uses a separate finite-volume argument.')


def check_central_bianchi(curl, length):
    """Each central face is the signed sum of five noncentral cube faces."""
    sites = {x: i for i, x in enumerate(itertools.product(range(length), repeat=4))}
    planes = list(itertools.combinations(range(4), 2))
    for central, (mu, nu) in enumerate(planes):
        rho = next(axis for axis in range(4) if axis not in (mu, nu))
        base = tuple(length-1 if axis == rho else 0 for axis in range(4))

        def face(axis, a, b):
            x = list(base)
            if axis is not None:
                x[axis] = (x[axis]+1) % length
            i = 6*sites[tuple(x)]+planes.index(tuple(sorted((a, b))))
            assert i >= 6
            return (1 if a < b else -1)*curl.getrow(i)

        cube = face(None, mu, nu)+face(nu, mu, rho)-face(None, mu, rho)
        cube = cube-face(mu, nu, rho)+face(None, nu, rho)
        assert (curl.getrow(central)-cube).nnz == 0


def propose_collar_duals(links, curl, block16, selected, kernel):
    """Propose multipliers, without using an optimizer to validate them."""
    from scipy.linalg import cho_factor, cho_solve
    from scipy.optimize import linprog
    from scipy.sparse import hstack

    length = kernel.shape[0]
    coords = np.array([x for x, mu in links])
    dirs = np.array([mu for x, mu in links])
    softness = block16.T @ block16 / 64
    stat = np.empty((len(selected), len(links)))
    for start in range(0, len(selected), 16):
        chunk = selected[start:start+16]
        delta = (coords[chunk, None, :]-coords[None, :, :]) % length
        indices = tuple(delta[:, :, axis] for axis in range(4))
        stat[start:start+len(chunk)] = kernel[indices+(dirs[chunk, None], dirs[None, :])]
        stat[start:start+len(chunk)] += softness[chunk].toarray()
    targets = curl[:6].toarray()
    shifts = cho_solve(cho_factor(stat[:, selected]), targets[:, selected].T).T
    tests = vstack((curl[6:], block16/16)).tocsr()
    signs = hstack((tests.T, -tests.T)).tocsc()
    denominator = 2**40
    for target, shift in zip(targets, shifts):
        residual = target-stat.T @ shift
        residual[np.abs(residual) < 1e-14] = 0
        proposal = linprog(np.ones(signs.shape[1]), A_eq=signs, b_eq=residual,
                           method='highs-ipm', options={'time_limit': 30})
        if not proposal.success:
            raise RuntimeError(proposal.message)
        weights = proposal.x[:tests.shape[0]]-proposal.x[tests.shape[0]:]
        yield (denominator, [int(round(x*denominator)) for x in shift],
               [int(round(x*denominator)) for x in weights])


def verify_generated_collar():
    """Verify physical curl bounds on two collars for the generated form.

    The residual is controlled by the primitive rooted Maxwell estimate and
    a cube identity. Neither puts a fixed bound on the exterior link logs.
    """
    from flint import acb, arb, ctx, fmpq

    links, curl, block16, _ = operators()
    length = 6
    bits = 128
    check_central_bianchi(curl, length)
    assert 203**2 > 40960
    assert curl.shape[0]-6+6*25+4*block16.shape[0] == 96**2
    root_mass_bound = 203*96
    tests16 = vstack((16*curl[6:], block16)).tocsr()
    softness = (block16.T @ block16).tocsr()
    regimes = [
        ([5, 0, 1, 2], F(15, 32), F(15, 32), F(2, 5)),
        ([4, 5, 0, 1, 2], F(1), F(1, 2), F(12, 25)),
    ]
    results = []
    with ctx.workprec(bits):
        modes = generated_modes(length)
        proposed_kernel = np.fft.ifftn(np.asarray(modes, dtype=np.complex128),
                                       axes=(0, 1, 2, 3)).real
        for bases, curl_cap, mismatch_cap, upper in regimes:
            selected = [i for i, (x, mu) in enumerate(links) if all(t in bases for t in x)]
            assert set(curl[:6].indices) <= set(selected)
            faces = []
            duals = propose_collar_duals(links, curl, block16, selected, proposed_kernel)
            for face, (denominator, shift, weights) in enumerate(duals):
                field = [0]*len(links)
                spatial = np.full((length,)*4+(4,), acb(0), dtype=object)
                for i, value in zip(selected, shift):
                    field[i] = value
                    x, mu = links[i]
                    spatial[x+(mu,)] = acb(fmpq(value, denominator))
                transformed = fourier_enclosure(spatial, inverse=False)
                product = np.sum(modes*transformed[..., None, :], axis=-1)
                back = fourier_enclosure(product, inverse=True)
                assert all(z.imag.contains(0) for z in back.flat)
                q_part = apply_integer(softness, field)
                test_part = apply_integer(tests16.T, weights)
                target = curl.getrow(face).toarray()[0]
                residual_l1 = arb(0)
                for i, (x, mu) in enumerate(links):
                    residual = int(target[i])-back[x+(mu,)].real-fmpq(q_part[i], 64*denominator)
                    residual -= fmpq(test_part[i], 16*denominator)
                    residual_l1 += abs(residual)
                cut = curl.shape[0]-6
                curl_cost = curl_cap*F(sum(abs(x) for x in weights[:cut]), denominator)
                mismatch_cost = mismatch_cap*F(sum(abs(x) for x in weights[cut:]), denominator)
                total = curl_cost+mismatch_cost
                certified = arb(fmpq(total.numerator, total.denominator))+root_mass_bound*residual_l1
                assert certified < arb(fmpq(upper.numerator, upper.denominator))
                shift_mass = F(sum(x*x for x in shift), denominator**2)
                assert shift_mass < 16
                witness_bytes = json.dumps([denominator, shift, weights], separators=(',', ':')).encode()
                faces.append(dict(plane=list(itertools.combinations(range(4), 2))[face],
                    curvature_cost=float(curl_cost), mismatch_cost=float(mismatch_cost),
                    residual_l1_upper=math.nextafter(float(residual_l1.upper()), math.inf),
                    physical_error_upper=math.nextafter(float(certified.upper()), math.inf),
                    shift_mass_upper=16, dual_sha256=hashlib.sha256(witness_bytes).hexdigest()))
            assert len(faces) == 6
            results.append(dict(free_roots=len(selected), origin_coordinates=bases,
                other_face_cap=str(curl_cap), mismatch_cap=str(mismatch_cap),
                certified_error_upper=str(upper), faces=faces))
    return dict(status='INTERVAL_PASS', precision_bits=bits, incoming_modes=length**4,
                fine_side=length, flat_next_side=length//2, root_sup_bound=root_mass_bound,
                collars=results,
                qualification='First generated Maxwell form. Error is between central curl and the displayed supported score direction. The nonlinear transfer and general collar estimates are separate arguments.')


def search():
    """Optional floating-point LP; its optimum is not the certified bound."""
    from scipy.optimize import linprog
    links, curl, block16, _ = operators()
    selected = [i for i, (x, _) in enumerate(links)
                if all(t in [5, 0, 1, 2] for t in x)]
    inequalities = vstack([curl[6:], block16/16]).tocsr()
    h64 = (64*(curl.T @ curl)+block16.T @ block16).tocsr()
    result = linprog(-curl.getrow(0).toarray().ravel(),
                     A_ub=vstack([inequalities, -inequalities]),
                     b_ub=np.full(2*inequalities.shape[0], 15/32),
                     A_eq=h64[selected]/64, b_eq=np.zeros(len(selected)),
                     bounds=[(None, None)]*len(links), method='highs-ipm',
                     options=dict(time_limit=60))
    assert result.success, result.message
    return dict(optimum=float(-result.fun),
                stationarity_residual=float(np.max(abs(h64[selected] @ result.x/64))),
                scope='Floating-point diagnostic only; not a certified upper bound.')


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--search', action='store_true')
    parser.add_argument('--generated', action='store_true')
    parser.add_argument('--generated-collar', action='store_true')
    parser.add_argument('--output', type=Path)
    args = parser.parse_args()
    path = BASE/'maxwell_cell_boundary_certificate.json'
    certificate = json.loads(path.read_text())
    result = verify(certificate)
    result['script_sha256'] = hashlib.sha256(Path(__file__).read_bytes()).hexdigest()
    result['certificate_sha256'] = hashlib.sha256(path.read_bytes()).hexdigest()
    if args.search:
        result['numerical_search'] = search()
    if args.generated:
        result['first_generated'] = verify_generated(certificate)
    if args.generated_collar:
        result['first_generated_collar'] = verify_generated_collar()
    text = json.dumps(result, indent=2)+'\n'
    if args.output:
        args.output.write_text(text)
    print(text, end='')


if __name__ == '__main__':
    main()
