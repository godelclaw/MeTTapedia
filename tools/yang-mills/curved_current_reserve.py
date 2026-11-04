#!/usr/bin/env python3
"""Curved-background diagnostic for the actual SU(2) current-noise reserve.

Every complementary Haar coordinate, finer history, ordered path, kernel
normalizer and variable Haar Jacobian is retained. The retained field has
two noncommuting Fourier profiles of thermal size. The Gaussian proposal
has the exact coupled linear-response mean, optionally displaced along
the selected Schur lift. It is only a proposal: all estimates use the
nonlinear importance weight on the entire radius-pi chart.

Selected rooted coordinates follow exp(b+t*A)*referenceLift(V), with their exact second Haar
contact, while complementary coordinates use Haar-preserving left shifts.
The mean score is NOT set to zero. A known Gaussian score is subtracted
only to stabilize the centered variance calculation. Antithetic pairs are
independent sampling units, not symmetries of the target law.

This is a finite-volume numerical diagnostic, not a rigorous enclosure,
a bound on unsampled tails, or a uniform generated-state theorem.
Requires numpy, scipy and the adjacent averaged_haar_reserve dependencies.
"""
from pathlib import Path
import argparse, hashlib, importlib.util, json, math, platform, time
import numpy as np
import scipy
from scipy.special import logsumexp

BASE = Path(__file__).parent
spec = importlib.util.spec_from_file_location('reserve', BASE/'averaged_haar_reserve.py')
r = importlib.util.module_from_spec(spec)
spec.loader.exec_module(r)
h = r.haar
DT = r.DT


def exp_vector(v):
    v = np.asarray(v, dtype=DT)
    radius = np.sqrt(np.sum(v*v, axis=-1))
    sinc = np.divide(np.sin(radius), radius, out=np.ones_like(radius), where=radius != 0)
    return np.concatenate((np.cos(radius)[..., None], sinc[..., None]*v), axis=-1)


def exp_coordinate_jet(v, a):
    """Exact scalar chain formulas; a local Taylor evaluation avoids cancellation."""
    v, a = np.asarray(v, DT), np.asarray(a, DT)
    z, dz, ddz = np.dot(v, v), 2*np.dot(v, a), 2*np.dot(a, a)
    if z < DT('.01'):
        # Ten terms have error far below the floating precision in this branch.
        def series(offset):
            co = [DT((-1)**k)/DT(math.factorial(2*k+offset)) for k in range(10)]
            val = sum(co[k]*z**k for k in range(10))
            first = sum(k*co[k]*z**(k-1) for k in range(1, 10))
            second = sum(k*(k-1)*co[k]*z**(k-2) for k in range(2, 10))
            return val, first, second
        c, cz, czz = series(0)
        f, fz, fzz = series(1)
        return np.stack((np.r_[c, f*v], np.r_[cz*dz, fz*dz*v+f*a],
            np.r_[czz*dz*dz+cz*ddz, (fzz*dz*dz+fz*ddz)*v+2*fz*dz*a]))
    t = np.sqrt(z)
    dt, ddt = dz/(2*t), ddz/(2*t)-dz*dz/(4*t**3)
    f = np.sin(t)/t
    ft = (t*np.cos(t)-np.sin(t))/t**2
    ftt = ((2-t*t)*np.sin(t)-2*t*np.cos(t))/t**3
    return np.stack((np.r_[np.cos(t), f*v],
        np.r_[-np.sin(t)*dt, ft*dt*v+f*a],
        np.r_[-np.cos(t)*dt*dt-np.sin(t)*ddt, (ftt*dt*dt+ft*ddt)*v+2*ft*dt*a]))


def haar_contact(v, a):
    v, a = np.asarray(v, DT), np.asarray(a, DT)
    z, va, aa = np.dot(v, v), np.dot(v, a), np.dot(a, a)
    if z < DT('.01'):
        # -2 log(sin(sqrt(z))/sqrt(z)); coefficients checked independently below.
        co = [DT(1)/3, DT(1)/90, DT(2)/2835, DT(1)/18900,
              DT(2)/467775, DT(691)/DT(1915538625)]
        first = sum((k+1)*c*z**k for k, c in enumerate(co))
        second = sum((k+1)*k*c*z**(k-1) for k, c in enumerate(co) if k)
        return 4*second*va*va+2*first*aa
    t = np.sqrt(z)
    dt, ddt = va/t, aa/t-va*va/t**3
    return 2*(1/np.sin(t)**2-1/t**2)*dt**2-2*(1/np.tan(t)-1/t)*ddt


def background(side, strength, phase):
    x = np.indices((side,)*4)
    out = np.zeros((side,)*4+(4, 3))
    out[..., 1, 2] = strength*np.sin(2*np.pi*x[0]/side+phase)
    out[..., 2, 1] = strength*np.cos(2*np.pi*x[3]/side+phase)
    return out


def response_mean(case, coarse):
    parent, out = coarse, []
    for k in range(1, case.model.depth+1):
        level = case.model.levels[k]
        xf = np.einsum('...ij,...jc->...ic', level['R'],
            np.fft.fftn(parent, axes=h.axes, norm='ortho'), optimize=True)
        x = np.fft.ifftn(xf, axes=h.axes, norm='ortho')
        assert np.max(abs(x.imag)) < 1e-9
        parent = np.stack([h.embed(x.real[..., c], level['L']) for c in range(3)], axis=-1)
        out.append(parent)
    return out


def quadratic(case, fields, coarse):
    parent, value = coarse, 0.
    for k, field in enumerate(fields, 1):
        level = case.model.levels[k]
        x = r.unembed(field, level['L'])
        delta = np.einsum('...ij,...jc->...ic', level['Q'],
            np.fft.fftn(x, axes=h.axes, norm='ortho'), optimize=True)
        delta -= np.fft.fftn(parent, axes=h.axes, norm='ortho')
        value += case.model.alpha*float(np.vdot(delta, delta).real)
        parent = field
    value += sum(case.model.curl(fields[-1][..., c]) for c in range(3))
    return value/2


def curved_cost(jets, coarse, beta, alpha, order=8):
    parent = r.identity_jet(coarse.shape[:-1])
    parent[..., 0, :] = exp_vector(coarse/np.sqrt(beta))
    total = DT(beta)*r.action_jets(jets[-1])
    minimum = 1.
    for fine in jets:
        mean = r.path_jets(fine)
        minimum = min(minimum, float(np.linalg.norm(mean[..., 0, :], axis=-1).min()))
        total += np.sum(r.kernel_jets(parent, mean, DT(alpha)*DT(beta), order), axis=tuple(range(5)))
        parent = fine
    return total, minimum


def selected_chart(case, means, coarse, beta):
    parent=exp_vector(coarse/np.sqrt(beta))
    charts=[]
    for e in case.selected:
        # Both selected links are the second edge at the coarse origin.
        assert tuple(e[:4])==tuple(int(i==e[4]) for i in range(4))
        base=parent[(0,0,0,0,e[4])]
        q=r.qmul(exp_vector(means[0][e]/np.sqrt(beta)),r.star(base))
        norm=np.linalg.norm(q[1:]);angle=np.arctan2(norm,q[0])
        v=q[1:]*(angle/norm) if norm else np.zeros(3,dtype=DT)
        assert np.max(abs(r.qmul(exp_vector(v),base)-exp_vector(means[0][e]/np.sqrt(beta))))<1e-14
        charts.append((v,base))
    return charts


def make_jets(case, fields, means, coarse, beta, sign):
    amplitudes = [sign*f+m for f, m in zip(fields, means)]
    jets, jac, inside = r.group_jets(amplitudes, case.shifts, beta)
    contact = DT(0)
    for e, a, (v,base) in zip(case.selected, case.sources, selected_chart(case,means,coarse,beta)):
        jets[0][e] = r.qmul(exp_coordinate_jet(v, a),base)
        radius = np.linalg.norm(means[0][e]/np.sqrt(beta))
        if radius:
            jac -= 2*np.log(np.sin(DT(radius))/DT(radius))
        contact += haar_contact(v, a)
    return jets, jac, inside, contact


def estimate(rows, leading, beta, selected_mass, score_center, contact):
    logw = np.array([-np.inf if x[0] is None else x[0] for x in rows])
    if not np.isfinite(logw).any():
        return dict(independent_pairs=len(rows), status='no positive weight')
    w = np.exp(logw-logsumexp(logw)+np.log(len(rows)))
    f = np.asarray([x[1:4] for x in rows])
    mean, second, rem = np.mean(w[:, None]*f, axis=0)
    variance = second-mean*mean
    correction = rem-variance+contact
    influence = w*((f[:, 2]-rem)-(f[:, 1]-second)+2*mean*(f[:, 0]-mean))
    stderr = float(np.std(influence, ddof=1)/np.sqrt(len(rows))) if len(rows)>1 else None
    actual_mean = score_center+mean
    return dict(independent_pairs=len(rows), selected_tangent_mass=selected_mass,
        reference_precision_per_mass=leading/selected_mass, known_gaussian_score=score_center,
        mean_score=float(actual_mean), residual_mean_score=float(mean),
        centered_score_variance=float(variance), remainder_contact=float(rem),
        selected_haar_contact=float(contact), total_correction=float(correction),
        normalized_hessian_per_mass=float((leading+correction/beta)/selected_mass),
        normalized_hessian_stderr=None if stderr is None else stderr/(beta*selected_mass),
        incorrect_uncentered_hessian_per_mass=float((leading+(correction-actual_mean**2)/beta)/selected_mass),
        observed_pair_ess=float(w.sum()**2/(w*w).sum()),
        log_weight_range=[float(logw[np.isfinite(logw)].min()),float(logw[np.isfinite(logw)].max())],
        zero_weight_pairs=int(np.sum(~np.isfinite(logw))),
        minimum_mean=float(min(x[4] for x in rows if x[4] is not None)))


def self_check(case, means, coarse, rng, offset):
    fields, energy, pin = case.draw(rng)
    mean_cross = (quadratic(case, [a+b for a,b in zip(means,case.shifts)],coarse)
        -quadratic(case,[a-b for a,b in zip(means,case.shifts)],coarse))/2
    expected = offset*case.leading
    gaussian_residual = abs(mean_cross-expected)
    beta=1000.
    jets,jac,inside,contact=make_jets(case,fields,means,coarse,beta,1)
    assert inside
    value,minimum=curved_cost(jets,coarse,beta,case.model.alpha)
    parent=exp_vector(coarse/np.sqrt(beta))
    direct=h.cost_of_fields(parent,[j[...,0,:] for j in jets],beta,case.model.alpha)[0]
    finite=[]
    def ray(t):
        out=[]
        for k,j in enumerate(jets):
            q=r.qmul(exp_vector(t*case.shifts[k]),j[...,0,:])
            if k==0:
                for e,a,(v,base) in zip(case.selected,case.sources,selected_chart(case,means,coarse,beta)):
                    q[e]=r.qmul(exp_vector(v+t*a),base)
            out.append(q)
        return h.cost_of_fields(parent,out,beta,case.model.alpha)[0]
    for dt in [1e-3,5e-4,2.5e-4]:
        plus,minus=ray(dt),ray(-dt)
        finite.append(dict(step=dt,first_error=float(abs((plus-minus)/(2*dt)-value[1])),
            second_error=float(abs((plus+minus-2*direct)/(dt*dt)-value[2]))))
    gc=h.random_group((case.model.side,)*4,rng)
    changed_parent=h.gauge(parent,gc);changed=[]
    for j in jets:
        q=j[...,0,:];gf=h.random_group(q.shape[:4],rng);gf[(slice(None,None,2),)*4]=gc
        changed.append(h.gauge(q,gf));gc=gf
    gauge=h.cost_of_fields(changed_parent,changed,beta,case.model.alpha)[0]
    high,_=curved_cost(jets,coarse,beta,case.model.alpha,order=10)
    assert pin<1e-10 and gaussian_residual<1e-7 and abs(float(value[0])-direct)<1e-6
    assert abs(gauge-direct)<1e-6 and finite[-1]['second_error']<.02
    return dict(selected_pin_residual=pin, gaussian_mean_stationarity_residual=gaussian_residual,
        direct_cost_residual=abs(float(value[0])-direct), nonabelian_gauge_cost_residual=abs(gauge-direct),
        finite_differences=finite, radial_expansion_order_residual=float(abs(value-high).max()),
        selected_haar_contact=float(contact), minimum_mean=minimum)


def main():
    ap=argparse.ArgumentParser()
    ap.add_argument('--side',type=int,default=3);ap.add_argument('--depth',type=int,default=1)
    ap.add_argument('--alpha',type=float,default=4);ap.add_argument('--strength',type=float,default=1)
    ap.add_argument('--selected-offset',type=float,default=1)
    ap.add_argument('--phase',type=float,default=.37)
    ap.add_argument('--betas',type=float,nargs='+',default=[1e4,1e5])
    ap.add_argument('--samples',type=int,default=32);ap.add_argument('--seed',type=int,default=20261104)
    ap.add_argument('--output',type=Path,required=True)
    args=ap.parse_args();assert args.side>=3 and args.depth>=1 and args.alpha>0 and args.samples>0
    assert all(b>0 for b in args.betas)
    started=time.monotonic();case=r.CurrentConditional(args.side,args.depth,args.alpha,'su2','two')
    coarse=background(args.side,args.strength,args.phase)
    means=[m+args.selected_offset*a for m,a in zip(response_mean(case,coarse),case.shifts)]
    rng=np.random.default_rng(args.seed);checks=self_check(case,means,coarse,rng,args.selected_offset)
    geometry={}
    for beta in args.betas:
        U=exp_vector(coarse/np.sqrt(beta));chords=[]
        for mu in range(4):
            for nu in range(mu+1,4):
                hol=r.qmul(r.qmul(r.qmul(U[...,mu,:],np.roll(U[...,nu,:],-1,axis=mu)),r.star(np.roll(U[...,mu,:],-1,axis=nu))),r.star(U[...,nu,:]))
                hol[...,0]-=1;chords.append(float(np.linalg.norm(hol,axis=-1).max()))
        geometry[str(beta)]=dict(maximum_retained_plaquette_chord=max(chords),thermal_retained_chord=math.sqrt(beta)*max(chords),selected_rooted_angles=[float(np.linalg.norm(v)) for v,base in selected_chart(case,means,coarse,beta)])
    print(json.dumps(dict(event='checks',elapsed=time.monotonic()-started,checks=checks)),flush=True)
    rows={str(b):[] for b in args.betas};contacts={};centres={str(b):math.sqrt(b)*case.leading*args.selected_offset for b in args.betas}
    def save():
        data=dict(scope=__doc__,parameters={k:v for k,v in vars(args).items() if k!='output'},checks=checks,geometry=geometry,
            selected_coordinates=case.selected,source_generators=case.sources.tolist(),leading_precision=case.leading,
            raw_rows=rows,row_columns=['log_pair_weight','within_pair_residual_score','within_pair_residual_score_squared','within_pair_remainder_contact','minimum_mean'],
            score_centres=centres,selected_haar_contacts=contacts,
            estimates={b:estimate(x,case.leading,float(b),case.selected_mass,centres[b],contacts[b]) for b,x in rows.items() if x},
            source_sha256=hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
            dependency_sha256={p.name:hashlib.sha256(p.read_bytes()).hexdigest() for p in [BASE/'averaged_haar_reserve.py',BASE/'averaged_haar_importance.py',BASE/'averaged_nonlinear_diagnostic.py']},
            versions=dict(python=platform.python_version(),numpy=np.__version__,scipy=scipy.__version__,longdouble_bits=np.finfo(DT).bits),
            elapsed_seconds=time.monotonic()-started,
            caution='Finite sampling and observed ESS do not bound unsampled rare tails or certify a uniform nonlinear reserve.')
        args.output.write_text(json.dumps(data,indent=2)+'\n')
    for i in range(args.samples):
        fields,energy,_=case.draw(rng)
        for beta in args.betas:
            pair=[];minimum=1.;key=str(beta)
            for sign in [1,-1]:
                jets,jac,inside,contact=make_jets(case,fields,means,coarse,beta,sign)
                contacts[key]=float(contact)
                if not inside:
                    pair.append((DT(-np.inf),DT(0),DT(0)));continue
                value,mn=curved_cost(jets,coarse,beta,args.alpha);minimum=min(minimum,mn)
                pair.append((-value[0]+energy+jac,value[1]-DT(centres[key]),value[2]-DT(beta)*DT(case.leading)))
            log0,log1=pair[0][0],pair[1][0]
            if not np.isfinite(log0) and not np.isfinite(log1):
                rows[key].append([None,0.,0.,0.,None]);continue
            weight0=np.exp(log0-np.logaddexp(log0,log1))
            def avg(a,b):return float(weight0*a+(1-weight0)*b)
            rows[key].append([float(np.logaddexp(log0,log1)-np.log(DT(2))),
                avg(pair[0][1],pair[1][1]),avg(pair[0][1]**2,pair[1][1]**2),avg(pair[0][2],pair[1][2]),minimum])
        if i==0 or (i+1)%8==0:
            save();print(json.dumps(dict(event='estimate',iteration=i+1,elapsed=time.monotonic()-started,
                estimates={b:estimate(x,case.leading,float(b),case.selected_mass,centres[b],contacts[b]) for b,x in rows.items()})),flush=True)
    save()

if __name__=='__main__':main()
