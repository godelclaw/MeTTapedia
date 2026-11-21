#!/usr/bin/env python3
"""Verify a fixed charged Gaussian conditional-center witness with Arb.

Four-dimensional sides 16 -> 8 -> 4, incoming Gaussian depth one, and penalty
four at both steps are fixed. The coarse adjoint phase is (pi/4,0,0,0).
The two charged colors are one complex field. The stored witness is dyadic;
its side-four Fourier transform uses Python integers and powers of i only.
All subsequent aliases, normalizers and rooted 49-coordinate solves use
complex balls. No floating optimizer, sampling or approximate solve is used.

The incoming diagonal propagator is the full 16-alias Maxwell average plus
1/4 of kernel noise. If w_mu=(1+cos(k_mu/2+pi*a_mu))/2 and
lambda=sum_mu 2(1-cos(k_mu/2+pi*a_mu)), its mu entry is
1/4+sum_a(prod_nu w_nu)*w_mu/(4*lambda). The weighted gauge projection
produces its physical precision. The next conditional solves
(M+4 Q*Q)A=4 Q*V with the actual ordered-path block and all 49 roots.
The Wilson quadratic action convention is beta/2 times this form.

The checked norm exceeds 0.356 with coarse curvature strictly below one.
A sqrt(2) amplitude change therefore exceeds the half-threshold. This only
rejects that enlarged-domain quiet-center estimate. It is not a nonlinear
Haar statement, a Lean proof or a counterexample to a signed-curvature reserve.

Requires python-flint. Example:
  python3 charged_center_certificate.py --precision 256 --output certificate.json
"""
from pathlib import Path
from datetime import datetime, timezone
from itertools import product
import argparse
import hashlib
import json
import time
import importlib.metadata
from flint import arb, acb, acb_mat, ctx
bits = list(product(range(2), repeat=4))
index = {v: i for (i, v) in enumerate(bits)}
free = []
for e in range(64):
    eps = bits[e // 4]
    mu = e % 4
    if not (eps[mu] == 0 and all((eps[nu] == 0 for nu in range(mu + 1, 4)))):
        free.append(e)
if len(free) != 49:
    raise ArithmeticError('Verification failed: len(free) == 49')
fi = {e: i for (i, e) in enumerate(free)}

def evaluate(witness: Path, precision: int) -> dict:
    """Reconstruct the mean from a fixed dyadic field, without numerical search."""
    ctx.prec = precision
    started = time.monotonic()
    side = 4
    N = 256
    scale = 1 << 36
    payload = json.loads(witness.read_text())['critical_witness']
    if payload['side'] != 4 or payload['dyadic_exponent'] != 36:
        raise ValueError('The witness must use side four and dyadic exponent 36')
    real = payload['real']
    imag = payload['imaginary']
    if len(real) != 1024 or len(imag) != 1024 or any((type(x) is not int for x in real + imag)):
        raise ValueError('The witness needs 1024 integer entries for each charged component')
    vr = [real[4 * i:4 * i + 4] for i in range(N)]
    vi = [imag[4 * i:4 * i + 4] for i in range(N)]
    sites = list(product(range(4), repeat=4))
    sn = {x: i for (i, x) in enumerate(sites)}
    roots = [acb((arb.pi() * k / 16).cos(), (arb.pi() * k / 16).sin()) for k in range(32)]
    # Exact forward DFT: the sign agrees with the Fourier symbol convention.
    fr = []
    fs = []
    for p in sites:
        rr = [0] * 4
        ii = [0] * 4
        for x in sites:
            power = -sum((x[k] * p[k] for k in range(4))) % 4
            (ar, ai) = (vr[sn[x]], vi[sn[x]])
            for mu in range(4):
                if power == 0:
                    rr[mu] += ar[mu]
                    ii[mu] += ai[mu]
                elif power == 1:
                    rr[mu] -= ai[mu]
                    ii[mu] += ar[mu]
                elif power == 2:
                    rr[mu] -= ar[mu]
                    ii[mu] -= ai[mu]
                else:
                    rr[mu] += ai[mu]
                    ii[mu] -= ar[mu]
        fr.append(rr)
        fs.append(ii)
    # Coarse covariant curvature, including the nontrivial flat holonomy.
    zeta = [roots[4], acb(1), acb(1), acb(1)]
    coarse_bound = arb(0)

    def value(i, mu):
        return acb(arb(vr[i][mu]) / scale, arb(vi[i][mu]) / scale)
    for (i, x) in enumerate(sites):
        for mu in range(4):
            for nu in range(mu + 1, 4):
                y = list(x)
                y[mu] = (y[mu] + 1) % 4
                z = list(x)
                z[nu] = (z[nu] + 1) % 4
                f = value(i, mu) + zeta[mu] * value(sn[tuple(y)], nu) - zeta[nu] * value(sn[tuple(z)], mu) - value(i, nu)
                a = abs(f)
                if a.upper() > coarse_bound.upper():
                    coarse_bound = a
    if not coarse_bound < 1:
        raise ArithmeticError('Verification failed: coarse_bound < 1')
    result = acb(0)
    for (row, p) in enumerate(sites):
        # Full incoming depth-one propagator; the independent noise is 1/4.
        priors = []
        for alias in bits:
            var = [arb(1) / 4 for _ in range(4)]
            for older in bits:
                z = [roots[(2 * p[mu] + 8 * alias[mu] + (1 if mu == 0 else 0) + 16 * older[mu]) % 32] for mu in range(4)]
                weights = [(1 + zz.real) / 2 for zz in z]
                lam = sum((2 * (1 - zz.real) for zz in z))
                if not lam > 0:
                    raise ArithmeticError('Verification failed: lam > 0')
                common = weights[0] * weights[1] * weights[2] * weights[3] / (4 * lam)
                for mu in range(4):
                    var[mu] += common * weights[mu]
            d = [roots[(4 * p[mu] + 16 * alias[mu] + (2 if mu == 0 else 0)) % 32] - 1 for mu in range(4)]
            w = [1 / a for a in var]
            v = [w[mu] * d[mu] for mu in range(4)]
            den = sum((w[mu] * (d[mu] * d[mu].conjugate()).real for mu in range(4)))
            if not den > 0:
                raise ArithmeticError('Verification failed: den > 0')
            priors.append([[acb(w[mu] if mu == nu else 0) - v[mu] * v[nu].conjugate() / den for nu in range(4)] for mu in range(4)])
        # Fold every fine alias into the sixteen cell corners.
        transformed = []
        for sig in bits:
            transformed.append([[sum(((-1) ** sum((sig[k] * a[k] for k in range(4))) * priors[i][mu][nu] for (i, a) in enumerate(bits))) / 16 for nu in range(4)] for mu in range(4)])
        phase = [roots[4 * sum((e[k] * p[k] for k in range(4))) % 32] for e in bits]
        # Actual sixteen ordered paths, with common-endpoint connectors.
        current = [roots[2], acb(1), acb(1), acb(1)]
        cm = [acb(0) for _ in range(49)]
        q = [[acb(0) for _ in range(49)] for _ in range(4)]
        for eps in bits:
            prefix = [0] * 4
            for mu in range(4):
                if eps[mu]:
                    edge = 4 * index[tuple(prefix)] + mu
                    if edge in fi:
                        cm[fi[edge]] += roots[2 * prefix[0] % 32] / 16
                    prefix[mu] += 1
            weight = roots[2 * eps[0] % 32] / 16
            for mu in range(4):
                edge = 4 * index[eps] + mu
                if edge in fi:
                    q[mu][fi[edge]] += weight
                nxt = list(eps)
                nxt[mu] = 1 - nxt[mu]
                edge = 4 * index[tuple(nxt)] + mu
                if edge in fi:
                    q[mu][fi[edge]] += weight * current[mu] * (roots[8 * p[mu] % 32] if eps[mu] else 1)
        for mu in range(4):
            D = current[mu] ** 2 * roots[8 * p[mu] % 32] - 1
            for k in range(49):
                q[mu][k] -= D * cm[k]
        h = []
        for a in free:
            eps = bits[a // 4]
            mu = a % 4
            line = []
            for b in free:
                eps2 = bits[b // 4]
                nu = b % 4
                sig = tuple((eps[k] ^ eps2[k] for k in range(4)))
                prior = phase[a // 4] * phase[b // 4].conjugate() * transformed[index[sig]][mu][nu]
                line.append(prior + 4 * sum((q[t][fi[a]].conjugate() * q[t][fi[b]] for t in range(4))))
            h.append(line)
        vhat = [acb(arb(fr[row][mu]) / scale, arb(fs[row][mu]) / scale) for mu in range(4)]
        rhs = acb_mat([[4 * sum((q[mu][k].conjugate() * vhat[mu] for mu in range(4)))] for k in range(49)])
        # Default solve propagates rigorous ball errors and verifies invertibility.
        solved = acb_mat(h).solve(rhs)
        eps = (0, 1, 0, 0)
        f = acb(0)

        def add(edge, coefficient):
            nonlocal f
            if edge in fi:
                f += coefficient * solved[fi[edge], 0]
        add(4 * index[eps], acb(1))
        add(4 * index[1, 1, 0, 0] + 1, current[0])
        add(4 * index[0, 0, 0, 0], -roots[8 * p[1] % 32])
        add(4 * index[eps] + 1, acb(-1))
        result += f / N
    norm = abs(result)
    if not norm > arb('0.356'):
        raise ArithmeticError("Verification failed: norm > arb('0.356')")
    scaled = arb(2).sqrt() * norm
    if not scaled > arb('0.503'):
        raise ArithmeticError("Verification failed: scaled > arb('0.503')")
    return dict(
        precision_bits=precision, side=4, incoming_depth=1,
        penalty_every_step=4, coarse_adjoint_phase='(pi/4,0,0,0)',
        fine_position=[0, 1, 0, 0], dyadic_exponent=36,
        coarse_curvature_upper=str(coarse_bound.upper()),
        conditional_mean=str(result), conditional_mean_norm=str(norm),
        sqrt2_scaled_mean=str(scaled), certified_lower='0.356',
        certified_sqrt2_lower='0.503', coarse_strictly_below_one=True,
        seconds=time.monotonic() - started,
        witness_sha256=hashlib.sha256(json.dumps(
            payload, sort_keys=True, separators=(',', ':')).encode()).hexdigest(),
        backend='python-flint ' + importlib.metadata.version('python-flint'))

if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--input', type=Path,
                        default=Path(__file__).with_name('averaged_charged_centers_results.json'))
    parser.add_argument('--precision', type=int, default=128)
    parser.add_argument('--output', type=Path)
    args = parser.parse_args()
    if args.precision < 64:
        parser.error('precision must be at least 64 bits')
    report = evaluate(args.input, args.precision)
    report.update(utc=datetime.now(timezone.utc).isoformat(),
                  scope='External interval check of a fixed complete Gaussian conditional; no Lean or nonlinear theorem.',
                  enlarged_domain_half_threshold_is_violated=True,
                  nonlinear_haar_counterexample=False,
                  script_sha256=hashlib.sha256(Path(__file__).read_bytes()).hexdigest())
    text = json.dumps(report, indent=2) + '\n'
    if args.output is not None:
        args.output.write_text(text)
    print(text, end='')
