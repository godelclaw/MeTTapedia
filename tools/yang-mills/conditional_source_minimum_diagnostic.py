#!/usr/bin/env python3
"""Conditional source offsets for the actual full-cell Maxwell block.

The eliminated coordinates are the 49 rooted link variables per cell. The
kernel is the full sixteen-path average with alpha=4. A source on one fine
(0,1) plaquette is rank one per color in this gauge. Its Gaussian integral
retains both the covariance determinant and its exact moving minimum.

The single Fourier response at momentum (0,pi,0,0) is computed with exact
rational matrices. Finite-torus covariance and spatial rows are floating
point diagnostics. None of these computations is a nonlinear Haar-law
estimate or a Lean theorem. Requires numpy, scipy, sympy and autograd.
"""

import argparse
import hashlib
import importlib.util
import itertools
import json
from pathlib import Path

import numpy as np
import sympy as sp
from sympy.polys.matrices import DomainMatrix


BASE = Path(__file__).resolve().parent


def load_tangent():
    spec = importlib.util.spec_from_file_location(
        "averaged_haar_importance", BASE / "averaged_haar_importance.py")
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


def exact_cell_operators(phase):
    """The actual tree-fixed curl and full path average at rational seam phases."""
    bits = list(itertools.product((0, 1), repeat=4))
    index = {e: i for i, e in enumerate(bits)}
    tree = []
    for eps in bits[1:]:
        mu = max(i for i in range(4) if eps[i])
        origin = list(eps)
        origin[mu] -= 1
        tree.append(4 * index[tuple(origin)] + mu)
    free = [i for i in range(64) if i not in tree]
    shifts = []
    for mu in range(4):
        shift = sp.zeros(16)
        for row, eps in enumerate(bits):
            nxt = list(eps)
            nxt[mu] = 1 - nxt[mu]
            shift[row, index[tuple(nxt)]] = phase[mu] if eps[mu] else 1
        shifts.append(shift)
    difference = [shift - sp.eye(16) for shift in shifts]
    curls = []
    for mu in range(4):
        for nu in range(mu + 1, 4):
            row = sp.zeros(16, 64)
            for i in range(16):
                for j in range(16):
                    row[i, 4 * j + mu] = -difference[nu][i, j]
                    row[i, 4 * j + nu] = difference[mu][i, j]
            curls.append(row)
    curl = sp.Matrix.vstack(*curls)
    connector = sp.zeros(1, 64)
    for eps in bits:
        prefix = [0] * 4
        for mu in range(4):
            if eps[mu]:
                connector[0, 4 * index[tuple(prefix)] + mu] += sp.Rational(1, 16)
                prefix[mu] += 1
    q = sp.zeros(4, 64)
    for mu in range(4):
        for j in range(16):
            q[mu, 4 * j + mu] = sum(
                (sp.eye(16) + shifts[mu])[i, j] for i in range(16)) / sp.Integer(16)
        q[mu, :] -= (phase[mu] - 1) * connector
    return bits, index, free, curl, q


def exact_mode():
    """Compute the retained source and its moving minimum over the rationals."""
    bits, index, free, curl, q = exact_cell_operators([1, -1, 1, 1])
    origin = index[(0, 1, 0, 0)]
    source = curl[origin, free]
    fine = (curl.T * curl).extract(free, free)
    q = q[:, free]
    h = fine + 4 * q.T * q
    h_domain = DomainMatrix.from_Matrix(h).to_field()
    x = h_domain.lu_solve(DomainMatrix.from_Matrix(source.T).to_field()).to_Matrix()
    mode = h_domain.lu_solve(DomainMatrix.from_Matrix(4*q.T[:,0]).to_field()).to_Matrix()
    assert h*mode == 4*q.T[:,0]
    fine_energy = (mode.T*fine*mode)[0]/2
    penalty = 2*((sp.eye(4)[:,0]-q*mode).T*(sp.eye(4)[:,0]-q*mode))[0]
    effective = 2-2*(q*mode)[0]
    assert fine_energy+penalty == effective
    assert h * x == source.T
    response = 4 * q * x
    assert response[0] != 0
    assert (source*mode)[0] == response[0]
    return dict(
        momentum=["0", "pi", "0", "0"],
        fine_plaquette=[0, 1], fine_origin=[0, 1, 0, 0],
        exact_source_row=[str(v) for v in source],
        exact_conditional_source_response=[str(v) for v in response],
        exact_source_column=[str(v) for v in x],
        exact_linear_system_residual="0",
        energy_normalization="mode energies are per coarse cell; selected fine-plaquette energy is for one plaquette",
        fine_Wilson_mode_energy=str(fine_energy),
        kernel_mode_energy=str(penalty),
        generated_mode_energy=str(effective),
        single_plaquette_mode_energy=str(response[0]**2/2),
        single_plaquette_to_generated_energy_ratio=str(response[0]**2/(2*effective)),
        conditional_mode_mean_for_unit_coarse_profile=str(response[0]),
        normalized_minimum_shift_lower_coefficient=str(response[0] ** 2 / 32),
        matrix_description="H=C* C+4 Q* Q in 49 rooted coordinates; Hx=C_T*, response=4Qx",
    )



def raw_influence_zero_mode():
    """An exact failure of raw-coordinate absolute Hessian dominance.

    This is the zero coarse-momentum symbol of the actual 49-coordinate
    averaged block, not an anchored-block matrix. It tests a sufficient
    comparison criterion; it is not a counterexample to Gaussian stability
    or to nonlinear Yang--Mills integration.
    """
    bits, index, free, curl, q = exact_cell_operators([1, 1, 1, 1])
    curl = curl[:, free]
    q = q[:, free]
    h = curl.T * curl + 4 * q.T * q
    h16 = 16 * h
    assert all(value.q == 1 for value in h16)
    column = free.index(4 * index[(0, 0, 1, 1)] + 3)
    diagonal = h[column, column]
    off = sum(abs(h[i, column]) for i in range(49) if i != column)
    direction3 = sp.Matrix([int(edge % 4 == 3) for edge in free])
    mass = (direction3.T * direction3)[0]
    energy = (direction3.T * h * direction3)[0]
    assert diagonal == sp.Rational(97, 16)
    assert off == sp.Rational(273, 16)
    assert mass == 8 and energy == 4
    assert off > diagonal
    matrix_hash = hashlib.sha256(
        np.array(h16, dtype="<i8").tobytes()).hexdigest()
    return dict(
        momentum=["0"] * 4, alpha=4, free_coordinates=49,
        column_free_edge=[0, 0, 1, 1, 3],
        diagonal=str(diagonal), absolute_off_diagonal_sum=str(off),
        direction3_mass=str(mass), direction3_energy=str(energy),
        direction3_Rayleigh_upper=str(energy / mass),
        trace_16H=str(sp.trace(h16)),
        absolute_off_diagonal_sum_16H=str(sum(abs(value) for value in h16) - sp.trace(h16)),
        matrix_16H_sha256=matrix_hash,
        interpretation="Strict raw-coordinate absolute column dominance fails in this exact cell symbol. A positive conditional gap alone does not discharge this sufficient influence criterion.",
        scope="Exact rational computation outside Lean. The normalized finite-beta Haar law and the generated nonlinear remainder are not replaced by this tangent.")

def source_symbol(module, p):
    origin = (0, 1, 0, 0)
    row = np.zeros(64, complex)
    for direction, link_direction, sign in [(1, 0, -1), (0, 1, 1)]:
        nxt = list(origin)
        nxt[direction] = 1 - nxt[direction]
        phase = np.exp(1j*p[direction]) if origin[direction] else 1
        row[4*module.index[tuple(nxt)]+link_direction] += sign*phase
        row[4*module.index[origin]+link_direction] -= sign
    return row[module.free]


def torus_row(module, side, rho, certificate):
    tangent = module.Tangent(side, 1, [0.] * 4, 4.)
    level = tangent.levels[1]
    source = np.empty((side,)*4+(49,),complex)
    for ii in itertools.product(range(side),repeat=4):
        source[ii] = source_symbol(module,2*np.pi*np.array(ii)/side)
    scaled = np.einsum('...i,...ij->...j',source,level["W"])
    covariance = float(np.mean(np.sum(abs(scaled)**2,axis=-1)))
    assert 0 < covariance <= 1 + 1e-11, covariance
    source_row = np.einsum('...ij,...i->...j',np.conj(level["R"]),np.conj(source))
    spatial = np.fft.ifftn(source_row, axes=(0, 1, 2, 3))
    imaginary = float(abs(spatial.imag).max())
    assert imaginary < 1e-10, imaginary
    spatial = spatial.real
    distance = np.max(np.minimum(np.indices((side,) * 4),
                                 side - np.indices((side,) * 4)), axis=0)
    shells = [dict(radius=r, maximum_row_norm=float(np.linalg.norm(
        spatial[distance == r], axis=-1).max())) for r in range(side // 2 + 1)]
    entropy = float(-1.5 * np.log1p(-rho * covariance))
    row = dict(side=side, eliminated_coordinates=49 * side ** 4,
               one_color_source_variance_times_beta=covariance,
               three_color_log_source_after_minimum_shift=entropy,
               rank_bound=-1.5 * float(np.log1p(-rho)),
               spatial_row_l2=float(np.linalg.norm(spatial)),
               imaginary_residual=imaginary, shells=shells, tangent_checks=tangent.diag)
    assert entropy <= row["rank_bound"] + 1e-12
    if side % 2 == 0:
        profile = (-1.) ** np.indices((side,) * 4)[1]
        response = float(np.sum(spatial[..., 0] * profile))
        exact = float(sp.Rational(certificate["conditional_mode_mean_for_unit_coarse_profile"]))
        assert abs(response - exact) < 1e-10, (response, exact)
        row["exact_mode_numeric_residual"] = abs(response - exact)
        # Evaluate the local tilted variational problem directly in real
        # space, independently of the scalar rank-one formula.
        coarse = np.zeros((side,)*4+(4,))
        coarse[...,0] = profile
        coarse_hat = np.fft.fftn(coarse,axes=(0,1,2,3),norm='ortho')
        mode_hat = np.einsum('...ij,...j->...i',level['R'],coarse_hat)
        force_hat = np.conj(source)/np.sqrt(side**4)
        inverse_force_hat = np.einsum('...ij,...j->...i',level['W'],
            np.einsum('...ij,...i->...j',np.conj(level['W']),force_hat))
        shifted_hat = mode_hat + rho*response/(1-rho*covariance)*inverse_force_hat
        def objective(coordinates_hat, tilt):
            coordinates = np.fft.ifftn(coordinates_hat,axes=(0,1,2,3),norm='ortho').real
            fine = module.embed(coordinates,side)
            maxwell = 0.
            selected = None
            for mu in range(4):
                for nu in range(mu+1,4):
                    field = fine[...,mu]+np.roll(fine[...,nu],-1,axis=mu)-np.roll(fine[...,mu],-1,axis=nu)-fine[...,nu]
                    maxwell += .5*float(np.sum(field**2))
                    if (mu,nu)==(0,1):selected=float(field[0,1,0,0])
            blocked_hat = np.einsum('...ij,...j->...i',level['Q'],coordinates_hat)
            penalty = 2*float(np.sum(abs(blocked_hat-coarse_hat)**2))
            return maxwell+penalty-tilt*selected**2/2,selected
        original,actual_mean = objective(mode_hat,0.)
        modified,_ = objective(shifted_hat,rho)
        predicted = rho*response**2/(2*(1-rho*covariance))
        residual = abs(original-modified-predicted)
        assert abs(actual_mean-response)<1e-10,(actual_mean,response)
        assert residual<1e-10,residual
        row['direct_minimum_shift_residual'] = residual
        examples = []
        for beta in (1e12, 1e16, 1e20):
            p = 128 * (1 + np.log(beta)) ** 2
            theta = p / np.sqrt(beta)
            amplitude = theta / 4
            minimum_shift = rho / (2 * (1 - rho * covariance)) * beta * (response * amplitude) ** 2
            assert 2 * abs(np.sin(amplitude)) <= theta / 2 * (1 + 1e-12)
            examples.append(dict(beta=beta, p=float(p), theta=float(theta),
                maximum_actual_Cartan_coarse_chord=float(2 * abs(np.sin(amplitude))),
                log_source_minimum_shift=float(minimum_shift),
                log_source_without_subtraction=float(entropy + minimum_shift)))
        row["regular_retained_profiles"] = examples
    return row


def run(sides, rho):
    assert 0 < rho < 1
    certificate = exact_mode()
    module = load_tangent()
    k, q = module.cell_operators([0., np.pi, 0., 0.], [0.] * 4)
    source = np.array([float(sp.Rational(v)) for v in certificate["exact_source_row"]])
    assert abs(source-source_symbol(module,[0.,np.pi,0.,0.])).max()<1e-12
    q = q[:, module.free]
    h = k[np.ix_(module.free, module.free)] + 4 * q.conj().T @ q
    numeric = 4 * q @ np.linalg.solve(h, source)
    exact = np.array([float(sp.Rational(x)) for x in certificate["exact_conditional_source_response"]])
    agreement = float(abs(numeric - exact).max())
    assert agreement < 1e-10
    return dict(alpha=4, rho=rho, colors=3,
        source="one fine (0,1) plaquette, one half of the squared Maxwell curl per color",
        exact_mode=certificate, exact_vs_existing_symbol_residual=agreement,
        raw_influence_zero_mode=raw_influence_zero_mode(),
        minimum_shift_over_rho_beta_generated_energy_upper=str(
            sp.Rational(1,24)/(1-sp.Rational(str(rho)))),
        retained_family="V0(x)=exp(I a (-1)^x1), other links1, a=p/(4 sqrt beta), even side. Every coarse plaquette chord<=theta/2, theta=p/sqrt beta.",
        rate_scope="rho is an independent Gaussian diagnostic tilt, not the frozen nonlinear source calibration.",
        rows=[torus_row(module, side, rho, certificate) for side in sides],
        formula="log E exp(rho beta F_T) = -(3/2)log(1-rho c) + rho beta |C_T m|²/(2(1-rho c))",
        interpretation="The determinant entropy is bounded by -(3/2)log(1-rho), but the retained minimum shift is a nonzero quadratic source. The Cartan retained family lies within the closed half-radius good plateau and its shift grows like p². Retain and match the induced source rather than discard it.",
        scope="Actual full-cell four-dimensional Gaussian tangent only. Finite-volume covariance values are floating point. Rational mode response is exact computation outside Lean. No nonlinear Haar estimate, generated-law source comparison or all-mode retained-source bound is proved.",
        source_hashes={name: hashlib.sha256((BASE / name).read_bytes()).hexdigest()
            for name in (Path(__file__).name, "averaged_haar_importance.py", "averaged_nonlinear_diagnostic.py")},
        versions=dict(numpy=np.__version__, sympy=sp.__version__))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--sides", nargs="+", type=int, default=[3, 4])
    parser.add_argument("--rho", type=float, default=1 / 64)
    parser.add_argument("--output", type=Path, required=True)
    args = parser.parse_args()
    assert all(side >= 3 for side in args.sides)
    result = run(args.sides, args.rho)
    args.output.write_text(json.dumps(result, indent=2) + "\n")
    print(json.dumps({"exact_response":result["exact_mode"]["exact_conditional_source_response"],
                      "sides":[row["side"] for row in result["rows"]],
                      "symbol_residual":result["exact_vs_existing_symbol_residual"]}))
