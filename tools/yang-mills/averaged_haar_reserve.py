#!/usr/bin/env python3
"""Finite-volume signed current-noise curvature under the full SU(2) Haar law.

One or two current root variables follow specified Lie directions; every
complementary group variable and all older histories are integrated. The
selected links are the direction-zero and optional direction-one second
edges in the coarse origin cell. The two-root SU(2) generators are I and J
at the identity and K and J at the Cartan toron, so the source directions
do not commute. These generators refer to the constant-background frame.
Gaussian
conditioning removes all coordinates of the selected roots, and its minimizing
lift removes the leading quadratic score. Analytic quaternion two-jets
retain noncommutative order, every normalized kernel and the finest Wilson
action once. The selected SU(2) Haar chart contributes a separate 2/3 contact.
The U(1) control uses one color, its uniform angle measure and I0 kernel
normalizer; its selected Haar contact is zero.

The Gaussian proposal is reweighted on the full radius-pi logarithmic chart,
not a regular-field restriction. Its variable Haar Jacobian is retained.
All three physical colors are sampled for SU(2); U(1) has one color.
Each independent sample is an antithetic pair. Within-pair score squares,
not squares of within-pair means, are retained for the variance.
The retained field is either the identity or the constant flat Cartan field
with every link equal to the quaternion -I (not the central element -1).
The SU(2) toron model retains separate neutral and charged Gaussian covariances
and all toron phases. Its selected SU(2) generators are charged, so simultaneous
conjugation by I reverses their signs while fixing the retained field.
Alpha is constant through the actual finite chain, and depth counts kernel
integrations. No running-coupling induction or volume-uniform reserve is
inferred. Errors and ESS are numerical diagnostics, not rigorous enclosures
or bounds on unsampled rare configurations. Requires numpy, scipy and
averaged_haar_importance.py with its dependencies.
"""
from pathlib import Path
import argparse, hashlib, importlib.util, json, math, platform, time
import numpy as np
from scipy.special import ive, logsumexp
import scipy

BASE = Path(__file__).parent
spec = importlib.util.spec_from_file_location('haar_importance', BASE / 'averaged_haar_importance.py')
haar = importlib.util.module_from_spec(spec)
spec.loader.exec_module(haar)
qmul, star = haar.qmul, haar.star
DT = np.longdouble
PI = np.arccos(DT(-1))


def jmul(q, r):
    a, b = q[..., 0, :], r[..., 0, :]
    return np.stack((qmul(a, b), qmul(q[..., 1, :], b) + qmul(a, r[..., 1, :]),
        qmul(q[..., 2, :], b) + 2*qmul(q[..., 1, :], r[..., 1, :]) + qmul(a, r[..., 2, :])), axis=-2)


def identity_jet(shape):
    out = np.zeros(tuple(shape)+(3, 4), dtype=DT)
    out[..., 0, 0] = 1
    return out


def path_jets(fine):
    one = identity_jet(tuple(x//2 for x in fine.shape[:4]))
    result = []
    for mu in range(4):
        mean = np.zeros_like(one)
        endpoint = [0]*4
        endpoint[mu] = 2
        for eps in haar.bits:
            a, b, prefix = one, one, [0]*4
            for nu in range(4):
                if eps[nu]:
                    a = jmul(a, haar.nonlin.sample_cell(fine[..., nu, :, :], prefix))
                    b = jmul(b, haar.nonlin.sample_cell(fine[..., nu, :, :],
                        [x+y for x, y in zip(prefix, endpoint)]))
                    prefix[nu] += 1
            second = list(eps)
            second[mu] += 1
            p = jmul(jmul(jmul(a, haar.nonlin.sample_cell(fine[..., mu, :, :], eps)),
                haar.nonlin.sample_cell(fine[..., mu, :, :], second)), star(b))
            mean += p/16
        result.append(mean)
    return np.stack(result, axis=-3)


def radial_j(x, order=8, group="su2"):
    """J(x)=log Z(x)-x and its first two derivatives for the named group.

    Scaled Bessel values are used up to 128; an explicitly recorded
    eight-term large-x expansion prevents subtractive cancellation above it.
    Changing the expansion order is an error diagnostic, not an enclosure.
    """
    nu = 1 if group == "su2" else 0
    power = DT(nu)+DT("0.5")
    c2 = DT(1)/(4*(nu+1))
    c4 = -DT(1)/(32*(nu+1)**2*(nu+2))
    c6 = DT(1)/(96*(nu+1)**3*(nu+2)*(nu+3))
    x = np.asarray(x, dtype=DT)
    value, first, second = (np.empty_like(x) for _ in range(3))
    small = x < DT('1e-3')
    z = x[small]
    value[small] = -z+c2*z*z+c4*z**4+c6*z**6
    first[small] = -1+2*c2*z+4*c4*z**3+6*c6*z**5
    second[small] = 2*c2+12*c4*z*z+30*c6*z**4
    medium = (~small) & (x <= 128)
    z = x[medium]
    a, b = ive(nu, np.asarray(z, float)), ive(nu+1, np.asarray(z, float))
    ratio = np.asarray(b/a, dtype=DT)
    value[medium] = np.log(np.asarray(a, dtype=DT))
    if nu == 1:
        value[medium] += np.log(2/z)
    first[medium] = ratio-1
    second[medium] = 1-ratio*ratio-2*power*ratio/z
    large = x > 128
    z = x[large]
    y = 1/z
    poly, py, pyy = np.ones_like(z), np.zeros_like(z), np.zeros_like(z)
    coefficient = DT(1)
    for k in range(1, order+1):
        coefficient *= -DT(4*nu*nu-(2*k-1)**2)/DT(8*k)
        poly += coefficient*y**k
        py += k*coefficient*y**(k-1)
        if k > 1:
            pyy += k*(k-1)*coefficient*y**(k-2)
    constant = (np.log(DT(2)) if nu else DT(0))-np.log(2*PI)/2
    value[large] = constant-power*np.log(z)+np.log(poly)
    first[large] = -power/z-py/(z*z*poly)
    second[large] = power/(z*z)+2*py/(z**3*poly)+(pyy/poly-(py/poly)**2)/z**4
    return value, first, second


def kernel_jets(parent, mean, s, order=8, group="su2"):
    q, q1, q2 = (mean[..., k, :] for k in range(3))
    v, v1, v2 = (parent[..., k, :] for k in range(3))
    r = np.sqrt(np.sum(q*q, axis=-1))
    nonzero = r > 0
    safe = np.where(nonzero, r, 1)
    r1 = np.sum(q*q1, axis=-1)/safe
    r2 = (np.sum(q1*q1+q*q2, axis=-1)-r1*r1)/safe
    a = q-r[..., None]*v
    a1 = q1-r1[..., None]*v-r[..., None]*v1
    a2 = q2-r2[..., None]*v-2*r1[..., None]*v1-r[..., None]*v2
    square = np.sum(a*a, axis=-1)
    pair = np.sum(a*a1, axis=-1)
    gap = square/(2*safe)
    gap1 = pair/safe-square*r1/(2*safe**2)
    gap2 = np.sum(a1*a1+a*a2, axis=-1)/safe-2*pair*r1/safe**2+square*(r1*r1/safe**3-r2/(2*safe**2))
    j, jp, jpp = radial_j(s*r, order, group)
    j0 = radial_j(np.asarray(s), order, group)[0]
    result = np.stack((s*gap+j-j0, s*gap1+s*jp*r1,
        s*gap2+s*jp*r2+s*s*jpp*r1*r1), axis=-1)
    if np.any(~nonzero):
        result[..., 0] = np.where(nonzero, result[..., 0], -j0)
        result[..., 1] = np.where(nonzero, result[..., 1], -s*np.sum(v*q1, axis=-1))
        at_zero = -s*np.sum(v*q2+2*v1*q1, axis=-1)+s*s*np.sum(q1*q1, axis=-1)/(4 if group == "su2" else 2)
        result[..., 2] = np.where(nonzero, result[..., 2], at_zero)
    return result


def action_jets(fine):
    out = np.zeros(3, dtype=DT)
    for mu in range(4):
        for nu in range(mu+1, 4):
            h = jmul(jmul(jmul(fine[..., mu, :, :], np.roll(fine[..., nu, :, :], -1, axis=mu)),
                star(np.roll(fine[..., mu, :, :], -1, axis=nu))), star(fine[..., nu, :, :]))
            h0 = h[..., 0, :].copy()
            h0[..., 0] -= 1
            out += np.array((np.sum(h0*h0)/2, np.sum(h0*h[..., 1, :]),
                np.sum(h[..., 1, :]*h[..., 1, :]+h0*h[..., 2, :])), dtype=DT)
    return out


def group_jets(amplitudes, shifts, beta, group="su2", backgrounds=None):
    fields, logjac, inside = [], DT(0), True
    for level, (a, m) in enumerate(zip(amplitudes, shifts)):
        v = np.asarray(a, dtype=DT)/np.sqrt(DT(beta))
        r = np.sqrt(np.sum(v*v, axis=-1))
        inside = inside and bool(np.all(r < PI))
        if inside and group == "su2":
            z = r*r
            small = r < DT('1e-3')
            log_sinc = np.empty_like(r)
            log_sinc[small] = -z[small]/6-z[small]**2/180-z[small]**3/2835-z[small]**4/37800
            log_sinc[~small] = np.log(np.sin(r[~small])/r[~small])
            logjac += 2*np.sum(log_sinc)
        q = np.concatenate((np.cos(r)[..., None], np.divide(np.sin(r), r, out=np.ones_like(r), where=r>0)[..., None]*v), axis=-1)
        if backgrounds is not None:
            angle = np.asarray(backgrounds[level], dtype=DT)
            bg = np.stack((np.cos(angle), np.sin(angle), np.zeros(4, dtype=DT), np.zeros(4, dtype=DT)), axis=-1)
            q = qmul(q, bg)
        generator = np.zeros_like(q)
        generator[..., 1:] = m
        fields.append(np.stack((q, qmul(generator, q), qmul(qmul(generator, generator), q)), axis=-2))
    return fields, logjac, inside


def cost_jets(fields, side, beta, alpha, order=8, group="su2", retained=None):
    total = DT(beta)*action_jets(fields[-1])
    parent = identity_jet((side,)*4+(4,))
    if retained is not None:
        parent[..., 0, :] = retained
    minimum_mean = 1.
    for fine in fields:
        mean = path_jets(fine)
        minimum_mean = min(minimum_mean, float(np.min(np.linalg.norm(mean[..., 0, :], axis=-1))))
        total += np.sum(kernel_jets(parent, mean, DT(alpha)*DT(beta), order, group), axis=tuple(range(5)))
        parent = fine
    return total, minimum_mean


def unembed(field, side):
    return np.stack([field[tuple(slice(int(v), None, 2) for v in haar.bits[e//4])+(e%4,)]
        for e in haar.free], axis=-2)


def gaussian_energy(model, fields, charged_model=None):
    coords = [unembed(f, model.side*2**k) for k, f in enumerate(fields)]
    if charged_model is not None:
        neutral = [f[..., 0] for f in fields]
        charged = [f[..., 1]+1j*f[..., 2] for f in fields]
        nr = [x[..., 0] for x in coords]
        cr = [x[..., 1]+1j*x[..., 2] for x in coords]
        return float(.5*(model.curl(neutral[-1])+model.alpha*model.mismatch(neutral, nr)+
            charged_model.curl(charged[-1])+charged_model.alpha*charged_model.mismatch(charged, cr)))
    value = 0.
    for color in range(3):
        scalar = [f[..., color] for f in fields]
        rows = [x[..., color] for x in coords]
        value += .5*(model.curl(scalar[-1])+model.alpha*model.mismatch(scalar, rows))
    return float(value)


def covariance_columns(model, selected, real):
    """Full conditional covariance columns, including every older response."""
    side, depth = model.side, model.depth
    w = model.levels[1]['W']
    inverse = np.einsum('...ik,...jk->...ij', w, w.conj(), optimize=True)
    columns, imaginary_residual = [], 0.
    for edge_tuple in selected:
        edge = 4*haar.index[edge_tuple[:4]]+edge_tuple[4]
        index = int(np.flatnonzero(haar.free == edge)[0])
        x = np.fft.ifftn(inverse[..., :, index]/side**2, axes=haar.axes, norm='ortho')
        if real:
            imaginary_residual = max(imaginary_residual, float(abs(x.imag).max()))
            x = x.real
        column, parent = [], haar.embed(x, side)
        column.append(parent)
        for k in range(2, depth+1):
            level = model.levels[k]
            xf = np.einsum('...ij,...j->...i', level['R'],
                np.fft.fftn(parent, axes=haar.axes, norm='ortho'), optimize=True)
            x = np.fft.ifftn(xf, axes=haar.axes, norm='ortho')
            if real:
                imaginary_residual = max(imaginary_residual, float(abs(x.imag).max()))
                x = x.real
            parent = haar.embed(x, level['L'])
            column.append(parent)
        columns.append(column)
    covariance = np.array([[c[0][e] for c in columns] for e in selected])
    return [np.stack([c[k] for c in columns], axis=-1) for k in range(depth)], covariance, imaginary_residual


class CurrentConditional:
    def __init__(self, side, depth, alpha, group="su2", patch="two", background="identity"):
        self.group, self.patch = group, patch
        self.background = background
        self.model = haar.Tangent(side, depth, [0]*4, alpha)
        theta = np.full(4, -np.pi*side/2) if background == "toron" else np.zeros(4)
        self.charged_model = (haar.Tangent(side, depth, theta, alpha)
            if background == "toron" and group == "su2" else None)
        self.backgrounds = ([theta/(side*2**k) for k in range(1, depth+1)]
            if background == "toron" else None)
        self.retained = None
        if background == "toron":
            self.retained = np.zeros((4, 4), dtype=DT)
            self.retained[:, 1] = -1
        self.selected = [(1, 0, 0, 0, 0)]
        if patch == "two":
            self.selected.append((0, 1, 0, 0, 1))
        sources = np.zeros((len(self.selected), 3))
        sources[0, 0] = 1
        if patch == "two":
            sources[1, 1 if group == "su2" else 0] = 1
        if background == "toron" and group == "su2":
            sources[:] = 0
            sources[0, 2] = 1
            if patch == "two":
                sources[1, 1] = 1
        self.sources = sources
        self.columns, selected_covariance, imaginary_residual = covariance_columns(self.model, self.selected, True)
        self.covariance_asymmetry = float(abs(selected_covariance-selected_covariance.T).max())
        self.inverse_selected = np.linalg.inv(selected_covariance)
        factors = self.inverse_selected@sources
        self.shifts = [np.einsum('...s,sc->...c', c, factors) for c in self.columns]
        self.charged_covariance_asymmetry = 0.
        if self.charged_model is not None:
            self.charged_columns, covariance, _ = covariance_columns(self.charged_model, self.selected, False)
            self.charged_covariance_asymmetry = float(abs(covariance-covariance.conj().T).max())
            self.inverse_charged_selected = np.linalg.inv(covariance)
            cf = self.inverse_charged_selected@(sources[:, 1]+1j*sources[:, 2])
            shifted = [np.einsum('...s,s->...', c, cf) for c in self.charged_columns]
            for m, z in zip(self.shifts, shifted):
                m[..., 1] = z.real
                m[..., 2] = z.imag
        self.selected_shift_residual = max(float(abs(self.shifts[0][e]-a).max())
            for e, a in zip(self.selected, sources))
        for e, a in zip(self.selected, sources):
            self.shifts[0][e] = a
        self.leading = float(np.sum(sources*factors))
        if self.charged_model is not None:
            cs = sources[:, 1]+1j*sources[:, 2]
            self.leading = float(sources[:, 0]@(self.inverse_selected@sources[:, 0])+
                np.vdot(cs, self.inverse_charged_selected@cs).real)
        self.selected_mass = float(np.sum(sources*sources))
        self.leading_residual = abs(2*gaussian_energy(self.model, self.shifts, self.charged_model)-self.leading)
        self.imaginary_residual = imaginary_residual
        assert self.leading_residual < 1e-8 and self.selected_shift_residual < 1e-10
        assert self.covariance_asymmetry < 1e-10 and imaginary_residual < 1e-10
        assert self.charged_covariance_asymmetry < 1e-10

    def draw(self, rng):
        noises = [rng.normal(size=(self.model.levels[k]['L'],)*4+(49, 3))
            for k in range(1, self.model.depth+1)]
        if self.group == "u1":
            for z in noises:
                z[..., 1:] = 0
        neutral, _, _ = self.model.draw([z[..., 0] for z in noises], real=True)
        charged_model = self.charged_model if self.charged_model is not None else self.model
        charged, _, _ = charged_model.draw([z[..., 1]+1j*z[..., 2] for z in noises])
        fields = [np.stack((a, b.real, b.imag), axis=-1) for a, b in zip(neutral, charged)]
        values = np.stack([fields[0][e] for e in self.selected])
        factors = self.inverse_selected@values
        fields = [f-np.einsum('...s,sc->...c', c, factors) for f, c in zip(fields, self.columns)]
        if self.charged_model is not None:
            cv = values[:, 1]+1j*values[:, 2]
            cf = self.inverse_charged_selected@cv
            # Recondition the charged colors from their original draw;
            # the neutral correction above applies only to color zero.
            cz = [a-np.einsum('...s,s->...', c, cf) for a, c in zip(charged, self.charged_columns)]
            for f, z in zip(fields, cz):
                f[..., 1] = z.real
                f[..., 2] = z.imag
        residual = max(float(abs(fields[0][e]).max()) for e in self.selected)
        for e in self.selected:
            fields[0][e] = 0
        return fields, gaussian_energy(self.model, fields, self.charged_model), residual


def estimate(rows, leading, beta, group="su2", selected_mass=1):
    logw = np.array([-np.inf if row[0] is None else row[0] for row in rows])
    score = np.array([row[1] for row in rows])
    score2 = np.array([row[2] for row in rows])
    contact = np.array([row[3] for row in rows])
    if not np.isfinite(logw).any():
        return dict(independent_pairs=len(rows), positive_weights=0, status="no positive weight", observed_ess=0)
    weights = np.exp(logw-logsumexp(logw)+np.log(len(rows)))
    mean = float(np.mean(weights*score))
    second_moment = float(np.mean(weights*score2))
    centered_variance = second_moment-mean*mean
    # At the identity retained/selected field, global half-turn covariance
    # gives an even selected marginal and hence exact zero mean score.
    variance = second_moment
    contact_mean = float(np.mean(weights*contact))
    haar_contact = (2/3 if group == "su2" else 0)*selected_mass
    correction = contact_mean-variance+haar_contact
    influence = weights*((contact-contact_mean)-(score2-variance))
    error = float(np.std(influence, ddof=1)/np.sqrt(len(rows))) if len(rows)>1 else None
    return dict(independent_pairs=len(rows), leading_precision=leading, selected_tangent_mass=selected_mass,
        leading_per_mass=leading/selected_mass, mean_score=mean, centered_variance_estimate=centered_variance, mean_remainder_contact=contact_mean,
        mean_absolute_remainder_contact=float(np.mean(weights*np.array([row[5] for row in rows]))),
        score_variance=variance, selected_haar_contact=haar_contact, total_correction=correction,
        correction_delta_stderr=error, normalized_hessian=leading+correction/beta,
        normalized_hessian_per_mass=(leading+correction/beta)/selected_mass,
        observed_pair_ess=float(weights.sum()**2/np.sum(weights**2)),
        zero_weight_pairs=int(np.sum(~np.isfinite(logw))),
        log_weight_range=[float(logw[np.isfinite(logw)].min()), float(logw[np.isfinite(logw)].max())])


def direct_cost(fields, side, beta, alpha, group, retained=None):
    parent = identity_jet((side,)*4+(4,))[..., 0, :]
    if retained is not None:
        parent[...] = retained
    cost = beta*haar.stable_action(fields[-1])
    strength = alpha*beta
    nu = 1 if group == "su2" else 0
    def j(x):
        value = np.log(ive(nu, np.asarray(x, float)))
        if nu == 1:
            value += np.log(2/np.asarray(x, float))
        return value
    for field in fields:
        mean = haar.nonlin.quaternion_paths(field, 4)
        r = np.linalg.norm(mean, axis=-1)
        residual = mean-r[..., None]*parent
        cost += float(np.sum(strength*np.sum(residual*residual, axis=-1)/(2*r)+j(strength*r)-j(strength)))
        parent = field
    return cost


def self_check(case, rng):
    fields, energy, selected_residual = case.draw(rng)
    beta, alpha, side = 1000., case.model.alpha, case.model.side
    jets, jac, inside = group_jets(fields, case.shifts, beta, case.group, case.backgrounds)
    assert inside
    total, minimum = cost_jets(jets, side, beta, alpha, group=case.group, retained=case.retained)
    control = direct_cost([q[..., 0, :] for q in jets], side, beta, alpha, case.group, case.retained)
    value_residual = abs(float(total[0])-control)
    m = case.shifts
    plus = gaussian_energy(case.model, [a+b for a, b in zip(fields, m)], case.charged_model)
    minus = gaussian_energy(case.model, [a-b for a, b in zip(fields, m)], case.charged_model)
    cross_residual = abs((plus-minus)/2)
    finite = []
    def value(t):
        shifted = []
        for q, gen in zip(jets, case.shifts):
            v = DT(t)*gen
            angle = np.sqrt(np.sum(v*v, axis=-1))
            sinc = np.divide(np.sin(angle), angle, out=np.ones_like(angle), where=angle>0)
            e = np.concatenate((np.cos(angle)[..., None], sinc[..., None]*v), axis=-1)
            shifted.append(qmul(e, q[..., 0, :]))
        return direct_cost(shifted, side, beta, alpha, case.group, case.retained)
    for h in [1e-3, 5e-4, 2.5e-4]:
        plus, minus = value(h), value(-h)
        finite.append(dict(step=h, score_error=float(abs((plus-minus)/(2*h)-total[1])),
            hessian_error=float(abs((plus+minus-2*control)/(h*h)-total[2]))))
    signs = [1, -1, -1] if case.background == "toron" and case.group == "su2" else [-1, -1, 1]
    flipped = [a*np.array(signs) for a in fields]
    flip_jets, flip_jac, _ = group_jets(flipped, case.shifts, beta, case.group, case.backgrounds)
    flip, _ = cost_jets(flip_jets, side, beta, alpha, group=case.group, retained=case.retained)
    symmetry = [float(abs(flip[0]-total[0])), float(abs(flip[1]+total[1])), float(abs(flip[2]-total[2]))]
    high, _ = cost_jets(jets, side, beta, alpha, order=10, group=case.group, retained=case.retained)
    expansion_error = float(abs(high-total).max())
    assert selected_residual < 1e-10 and value_residual < 1e-6 and cross_residual < 1e-7
    assert max(symmetry) < 1e-7 and finite[-1]['hessian_error'] < 1e-2
    return dict(selected_constraint_residual=selected_residual, leading_schur_residual=case.leading_residual,
        gaussian_cross_score_residual=cross_residual, analytic_value_residual=value_residual,
        finite_differences=finite, half_turn_symmetry_residuals=symmetry, covariance_asymmetry=case.covariance_asymmetry,
        charged_covariance_asymmetry=case.charged_covariance_asymmetry,
        selected_source_shift_residual=case.selected_shift_residual, neutral_imaginary_residual=case.imaginary_residual,
        radial_expansion_order_residual=expansion_error, minimum_mean=minimum)


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--side', type=int, default=3)
    ap.add_argument('--depth', type=int, default=1)
    ap.add_argument('--alpha', type=float, default=4)
    ap.add_argument('--group', choices=['su2', 'u1'], default='su2')
    ap.add_argument('--patch', choices=['one', 'two'], default='two')
    ap.add_argument('--background', choices=['identity', 'toron'], default='identity')
    ap.add_argument('--betas', type=float, nargs='+', default=[1e4, 1e5, 1e6])
    ap.add_argument('--samples', type=int, default=64)
    ap.add_argument('--seed', type=int, default=20261030)
    ap.add_argument('--output', type=Path, required=True)
    args = ap.parse_args()
    assert args.side >= 3 and args.depth >= 1 and args.alpha > 0 and args.samples > 0
    assert all(beta > 0 for beta in args.betas)
    start = time.monotonic()
    case = CurrentConditional(args.side, args.depth, args.alpha, args.group, args.patch, args.background)
    rng = np.random.default_rng(args.seed)
    checks = self_check(case, rng)
    print(json.dumps(dict(event='self_check', seconds=time.monotonic()-start, checks=checks)), flush=True)
    rows = {str(b): [] for b in args.betas}
    def save():
        data = dict(scope=__doc__, parameters={k: v for k, v in vars(args).items() if k != 'output'},
            checks=checks, diagnostics=case.model.diag,
            charged_diagnostics=case.charged_model.diag if case.charged_model is not None else None,
            leading_precision=case.leading, selected_coordinates=case.selected, source_generators=case.sources.tolist(),
            constant_background_angles=[a.tolist() for a in case.backgrounds] if case.backgrounds is not None else None,
            retained_background=case.retained.astype(float).tolist() if case.retained is not None else None,
            harmonic_shift_coordinate_mass_by_layer=[float(np.sum(m*m)) for m in case.shifts],
            raw_rows=rows, row_columns=['log_pair_importance_weight', 'within_pair_score_mean', 'within_pair_score_square_mean', 'within_pair_remainder_contact_mean', 'minimum_mean', 'within_pair_absolute_remainder_contact_mean'],
            estimates={b: estimate(r, case.leading, float(b), case.group, case.selected_mass) for b, r in rows.items() if r},
            source_sha256=hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
            dependencies={p.name: hashlib.sha256(p.read_bytes()).hexdigest() for p in [BASE/'averaged_haar_importance.py', BASE/'averaged_nonlinear_diagnostic.py']},
            versions=dict(python=platform.python_version(), numpy=np.__version__, scipy=scipy.__version__, longdouble_bits=np.finfo(DT).bits),
            elapsed_seconds=time.monotonic()-start,
            score_mean_convention='At the declared retained/selected fields, the simultaneous half turn (or relative U1 inversion) reverses every selected source and makes the selected marginal even. For the SU(2) Cartan toron this uses charged sources and the half turn about I, which fixes the background. Its score has exact mean zero by Haar invariance. This is an analytic symmetry argument, not an additional Lean theorem here. The sampled mean and centered variance are also reported.',
            zero_weight_encoding='A null log weight represents a zero-weight proposal outside the full Haar chart.',
            caution='Finite-volume self-normalized importance estimates and delta-method errors are not rigorous enclosures, tail bounds, or a volume/depth-uniform theorem. The reported history-coordinate masses are not a uniform current kinetic norm.')
        args.output.write_text(json.dumps(data, indent=2)+'\n')
    for i in range(args.samples):
        fields, energy, _ = case.draw(rng)
        for beta in args.betas:
            pair, minimum = [], 1.
            for sign in [1, -1]:
                jets, jac, inside = group_jets([sign*f for f in fields], case.shifts, beta, case.group, case.backgrounds)
                if not inside:
                    break
                value, mean_norm = cost_jets(jets, args.side, beta, args.alpha, group=case.group, retained=case.retained)
                minimum = min(minimum, mean_norm)
                pair.append((-value[0]+energy+jac, value[1], value[2]-DT(beta)*DT(case.leading)))
            if len(pair) != 2:
                rows[str(beta)].append([None, 0., 0., 0., None, 0.])
                continue
            log0, log1 = pair[0][0], pair[1][0]
            delta = np.tanh((log0-log1)/2)
            def weighted(a, b):
                return float((a+b)/2+delta*(a-b)/2)
            score_mean = weighted(pair[0][1], pair[1][1])
            score_square = weighted(pair[0][1]**2, pair[1][1]**2)
            contact_mean = weighted(pair[0][2], pair[1][2])
            absolute_contact = weighted(abs(pair[0][2]), abs(pair[1][2]))
            rows[str(beta)].append([float(np.logaddexp(log0, log1)-np.log(DT(2))),
                score_mean, score_square, contact_mean, minimum, absolute_contact])
        if i == 0 or (i+1) % 8 == 0:
            save()
            print(json.dumps(dict(event='estimate', iteration=i+1, seconds=time.monotonic()-start,
                estimates={b: estimate(r, case.leading, float(b), case.group, case.selected_mass) for b, r in rows.items()})), flush=True)
    save()


if __name__ == '__main__':
    main()
