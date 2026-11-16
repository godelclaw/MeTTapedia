"""Observe compatible Gaussian high-field feedback with original thresholds.

Snapshot mode assumes the Kida datum of ReflectionFlow; legacy checkpoint
provenance is external. An endpoint diagnostic is neither an actual-history
payment nor a continuum enclosure. Exact jet checks retain the transport
commutator and canonical pressure, without closing the evolved Fourier modes.
"""
import argparse
import json
import numpy as np
from full_history import cross
from kida_pelz_symmetry import ReflectionFlow
from critical_joint_replay import generated_fields, reflection_observation


def reflection_fine(m, state, time, delta, initial_strain_upper=10.):
    b, r2, fullwork, diffusion = reflection_observation(m, state, time, delta)[:4]
    sigma = m.viscosity / initial_strain_upper
    P = -np.expm1(-sigma*m.ksq)
    wh = -cross(m.k, b)
    eta = m.decode_vector(wh, m.vorticity_parities)
    bh = P*b
    v = m.decode_vector(P*wh, m.vorticity_parities)
    a = 1.5/(delta*delta+np.sum(v*v, axis=0))**.25
    ae = 1.5/(delta*delta+r2)**.25
    p, q, zh = v
    kx, ky, kz = m.k
    inv = np.divide(1, kx*kx+ky*ky, out=np.zeros_like(kx), where=kx*kx+ky*ky > 0)
    clipped = np.clip(eta[2], -16., 16.)
    nh = m.encode(clipped, m.vorticity_parities[2])
    lost = float(np.linalg.norm(m.decode(nh, m.vorticity_parities[2])-clipped)
                 / max(np.linalg.norm(clipped), 1e-300))
    del clipped
    def hc(hat):
        return a*((p*p-q*q)*m.decode(kx*ky*inv*hat, (0, 0, 0))
                  + p*q*m.decode((kx*kx-ky*ky)*inv*hat, (1, 1, 0)))
    geo = hc(P*nh)
    normal = hc(P*(wh[2]-nh))
    ehat = kz*bh[2]
    e = m.decode(ehat, (0, 0, 0))
    div = -a*p*p*m.decode(kx*kx*inv*ehat, (0, 0, 0))
    div += 2*a*p*q*m.decode(kx*ky*inv*ehat, (1, 1, 0))
    div -= a*q*q*m.decode(ky*ky*inv*ehat, (0, 0, 0))
    tilt = 2*a*zh*(p*m.decode(-kz*bh[0], (1, 0, 1))
                   + q*m.decode(-kz*bh[1], (0, 1, 1)))
    compression = a*zh*zh*e
    pure = np.zeros_like(e)
    full_high = np.zeros_like(e)
    mixed = np.zeros_like(e)
    weight = np.zeros_like(e)
    for i in range(3):
        for j in range(3):
            parity = list(m.velocity_parities[i])
            sign = 1 if parity[j] else -1
            parity[j] = 1-parity[j]
            g = m.decode(sign*m.k[j]*bh[i], tuple(parity))
            vv = v[i]*v[j]*g
            ee = eta[i]*eta[j]*g
            pure += a*vv
            full_high += ae*ee
            mixed += ae*(ee-vv)
            weight += (ae-a)*vv
    low = fullwork-full_high
    scale = max(1., float(np.max(np.abs(fullwork))), float(np.max(np.abs(pure))))
    block_error = float(np.max(np.abs(geo+normal+div+tilt+compression-pure)))
    slot_error = float(np.max(np.abs(low+mixed+weight+pure-fullwork)))
    if max(block_error, slot_error) > 1e-9*scale:
        raise ArithmeticError('compatible high-field reconstruction failed')
    integral = lambda f: float(m.area*np.sum(f))
    out = {name: integral(value) for name, value in [
        ('geometric_high_coarse', geo), ('normal_high_excess', normal),
        ('horizontal_divergence', div), ('tilting', tilt),
        ('compression', compression), ('pure_high', pure),
        ('low_strain', low), ('mixed_recipients', mixed), ('weight_correction', weight),
        ('full_self_work', fullwork)]}
    out['fine_3D'] = sum(out[k] for k in ['normal_high_excess', 'horizontal_divergence', 'tilting', 'compression'])
    out['full_half_diffusion'] = .5*m.viscosity*integral(diffusion)
    out['fine_3D_half_excess'] = out['fine_3D']-out['full_half_diffusion']
    out.update({'sigma_original': sigma, 'initial_strain_upper_bound': initial_strain_upper,
        'original_normal_maximum': 8., 'normal_clip_threshold_original': 16.,
        'delta_original': delta, 'block_max_error': block_error, 'slot_max_error': slot_error,
        'clipping_dropped_nyquist_relative_L2': lost,
        'generated_enstrophy': integral(r2), 'high_enstrophy': integral(np.sum(v*v, axis=0)),
        'scope': 'same frozen field, original heat and thresholds; no time integration, PDE enclosure or original-data payment'})
    return out


def complex_fine(m, state, time, delta, initial_strain_upper=10.):
    # Independent full-complex operator calibration on a midpoint grid.
    phase = np.exp(1j*np.sum(m.k, axis=0)*np.pi/m.n)
    b = generated_fields(m, state, time)*phase
    wh = 1j*cross(m.k, b)
    P = -np.expm1(-m.viscosity/positive_parameter(initial_strain_upper)*m.ksq)
    bh = P*b
    decode = lambda a: m.ifft(a).real
    eta = decode(wh)
    v = decode(P*wh)
    av = 1.5/(delta*delta+np.sum(v*v, axis=0))**.25
    ae = 1.5/(delta*delta+np.sum(eta*eta, axis=0))**.25
    kx, ky, kz = m.k
    inv = np.divide(1, kx*kx+ky*ky, out=np.zeros_like(kx), where=kx*kx+ky*ky > 0)
    nh = m.fft(np.clip(eta[2], -16., 16.))
    nh[np.any(np.abs(m.k) == m.n/2, axis=0)] = 0
    p, q, zh = v
    def hc(hat):
        return av*((p*p-q*q)*decode(-kx*ky*inv*hat)
                   + p*q*decode((kx*kx-ky*ky)*inv*hat))
    geo = hc(P*nh)
    normal = hc(P*(wh[2]-nh))
    ehat = 1j*kz*bh[2]
    div = -av*(p*p*decode(kx*kx*inv*ehat)
               + 2*p*q*decode(kx*ky*inv*ehat)+q*q*decode(ky*ky*inv*ehat))
    d = decode(1j*kz*bh)
    tilt = 2*av*zh*(p*d[0]+q*d[1])
    compression = av*zh*zh*d[2]
    pure = np.zeros_like(p)
    low = np.zeros_like(p)
    mixed = np.zeros_like(p)
    weight = np.zeros_like(p)
    full = np.zeros_like(p)
    for i in range(3):
        for j in range(3):
            g = decode(1j*m.k[j]*bh[i])
            gl = decode(1j*m.k[j]*(b[i]-bh[i]))
            vv = v[i]*v[j]*g
            ee = eta[i]*eta[j]*g
            pure += av*vv
            low += ae*eta[i]*eta[j]*gl
            mixed += ae*(ee-vv)
            weight += (ae-av)*vv
            full += ae*eta[i]*eta[j]*(g+gl)
    integral = lambda f: float((2*np.pi)**3*np.mean(f))
    return {name: integral(value) for name, value in [
        ('geometric_high_coarse', geo), ('normal_high_excess', normal),
        ('horizontal_divergence', div), ('tilting', tilt), ('compression', compression),
        ('pure_high', pure), ('low_strain', low), ('mixed_recipients', mixed),
        ('weight_correction', weight), ('full_self_work', full)]}


def positive_parameter(value):
    if not np.isfinite(value) or value <= 0:
        raise ValueError('positive finite original bound required')
    return value


def exact_evolution():
    import sympy as s
    import mixed_parent_action as f
    from generated_curl_critical import datum
    u0 = datum(s.Rational(1, 4))
    V, pressure = f.source(u0)
    P = lambda v: f.vadd(v, f.vscale(-1, f.heat(v, s.Rational(1, 2))))
    comm = f.vadd(f.adv(u0, P(V)), f.vscale(-1, P(f.adv(u0, V))))
    norm = f.energy(comm)
    f.need(norm > 0, 'the actual first-generated jet has a nonzero transport/filter commutator')
    gradp = [f.dx(pressure, j) for j in range(3)]
    birth = f.vscale(-1, P(f.vadd(gradp, f.adv(u0, u0))))
    f.exact(birth, P(V), 'initial high birth retains pressure and original heat transport')
    axispressure = P([f.dx(a, 2) for a in gradp])
    f.need(f.energy(axispressure) > 0, 'the high-axis equation retains a nonzero pressure Hessian')
    r, sigma = s.symbols('r sigma', positive=True)
    moment = 4*s.pi*s.integrate(r**3*s.exp(-r*r/(4*sigma)), (r, 0, s.oo))/(4*s.pi*sigma)**s.Rational(3, 2)
    f.zero(moment-4*s.sqrt(sigma/s.pi), 'the heat increment price keeps its exact first moment')
    def rational_summary(value):
        return {'exact': str(value), 'decimal': float(value)}
    return {'filter_for_exact_jet': 'sigma=log(2), fixed originally; NOT the snapshot filter',
        'commutator_leading_coefficient_L2_mean_squared': rational_summary(norm),
        'pressure_axis_mean_squared': rational_summary(f.energy(axispressure)),
        'canonical_pressure_modes': len(pressure),
        'heat_kernel_first_moment': str(moment),
        'actual_commutator_payment': 'integral ||[u.grad,P]b||L1 <=4sqrt(sigma/pi)E0/nu on every actual prefix, BOTH domains',
        'payment_limit': 'weak L1 source payment; derivative-weighted critical test still unpaid',
        'actual_high_velocity_equation': 'L_u bh=-P grad p-P(u.grad h)+[u.grad,P]b',
        'actual_high_curl_equation': 'L_u v=P(eta.grad u+xi.grad u-u.grad xi)+[u.grad,P]eta, xi=curl h',
        'scope': 'exact initial jets of an actual smooth local datum; analytic local-NS transfer, not a closed finite-mode history or payment'}


def check():
    from kida_pelz_history import KidaPelzFlow
    ref = ReflectionFlow(48, .001, [])
    full = KidaPelzFlow(48, .001, [])
    def fixture(m):
        return m.initial+5*(m.rhs(m.initial)[0]+m.viscosity*m.ksq*m.initial)
    one = reflection_fine(ref, fixture(ref), .3, 10.)
    two = complex_fine(full, fixture(full), .3, 10.)
    errors = {k: abs(one[k]-two[k]) for k in two}
    if max(errors.values()) > 1e-8*max(1., *(abs(v) for v in two.values())):
        raise ArithmeticError('independent high-field operators differ')
    return {'exact_evolution': exact_evolution(), 'independent_operator_errors': errors,
        'fixture': one, 'fixture_scope': 'solenoidal operator fixture, not an evolved NS history'}


if __name__ == '__main__':
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--check', action='store_true')
    ap.add_argument('--checkpoint')
    ap.add_argument('--delta', type=float, default=10.)
    args = ap.parse_args()
    positive_parameter(args.delta)
    if args.check:
        out = check()
    elif args.checkpoint:
        with np.load(args.checkpoint, allow_pickle=False) as data:
            cfg = json.loads(str(data['configuration']))
            state = data['velocity'].copy()
            time = float(data['time'])
        if cfg.get('backend') != 'reflections' or cfg['n'] < 8 or cfg['n'] % 2:
            ap.error('preserved Kida reflection field required')
        positive_parameter(cfg['viscosity'])
        if not np.isfinite(time) or time < 0:
            ap.error('nonnegative finite snapshot time required')
        m = ReflectionFlow(cfg['n'], cfg['viscosity'], [])
        if state.shape != m.initial.shape or not np.all(np.isfinite(state)):
            ap.error('snapshot coefficients or shape invalid')
        out = reflection_fine(m, state, time, args.delta)
        out.update({'time': time, 'n': m.n, 'viscosity': m.viscosity,
            'recorded_maximum_step': cfg['step'], 'new_NS_evolution': False})
    else:
        ap.error('supply --check or --checkpoint')
    print(json.dumps(out, indent=2, sort_keys=True, allow_nan=False))
