#!/usr/bin/env python3
"""A triangular SU(2) source flow for the actual coupled two-scale cost.

The source map is the smooth sphere diffeomorphism
  (u0,v) -> ((41*u0-9)/(41-9*u0),40*v/(41-9*u0)).
Its inverse changes -9 to +9. Its Haar Jacobian is
  (40/(41-9*u0))^3 <= (5/4)^3=125/64.
All other free group variables are left-translated by exp(b_i*Im u).
They have conditional Haar Jacobian one, although b_i depends on geometry.
The coefficient is the full coupled Gaussian covariance column divided by
four times its source variance. Thus the linearized map exactly pays the
quadratic source of rate 9/(25*sourceVariance), with all older responses.

This script checks the literal nonlinear action difference, normalizers,
group inverse and tangent Jacobian numerically. It proves no uniform
nonlinear bound, Haar change-of-variables theorem or bad-field estimate.
"""
from pathlib import Path
import argparse, hashlib, importlib.util, json, time
import numpy as np
from scipy.special import logsumexp
from scipy.integrate import quad
BASE=Path(__file__).parent
def load(name,p):
    spec=importlib.util.spec_from_file_location(name,p);m=importlib.util.module_from_spec(spec);spec.loader.exec_module(m);return m
haar=load('source_flow_haar',BASE/'averaged_haar_importance.py')
reserve=load('source_flow_reserve',BASE/'averaged_haar_reserve.py')

def paired_stderr(values):
    values=np.asarray(values).reshape(-1,2).mean(axis=1)
    return float(values.std(ddof=1)/np.sqrt(len(values))) if len(values)>1 else None

def expq(a):
    r=np.linalg.norm(a,axis=-1)
    return np.concatenate((np.cos(r)[...,None],np.sinc(r/np.pi)[...,None]*a),axis=-1)

def mobius(u,inverse=False):
    sign=-1 if inverse else 1
    den=41-sign*9*u[...,0]
    return np.concatenate((((41*u[...,0]-sign*9)/den)[...,None],40*u[...,1:]/den[...,None]),axis=-1)

def transform(fields,columns,c,source,inverse=False):
    oldsource=mobius(fields[0][source],True) if inverse else fields[0][source]
    direction=oldsource[1:]*(-1 if inverse else 1)/(4*c)
    out=[haar.qmul(expq(col[...,None]*direction),u) for col,u in zip(columns,fields)]
    out[0][source]=oldsource if inverse else mobius(oldsource)
    return out

def summarize(rows):
    lw=np.array([x['log_weight'] if x['log_weight'] is not None else -np.inf for pair in rows for x in pair]);n=len(lw)
    if not np.isfinite(lw).any():
        return {'pairs':len(rows),'status':'NO_POSITIVE_FULL_CHART_WEIGHTS'}
    w=np.exp(lw-logsumexp(lw)+np.log(n));p=w.reshape(-1,2).mean(axis=1)
    d=np.array([x['cost_source_residual'] for pair in rows for x in pair])
    j=np.array([x['log_jacobian'] for pair in rows for x in pair])
    f=np.exp(j-d);direct=np.array([x['direct_source_spatial_mean'] for pair in rows for x in pair])
    mean=float(np.mean(w*f));dm=float(np.mean(w*direct));ess=float(p.sum()**2/np.sum(p*p))
    return {'pairs':len(rows),'importance_pair_ess':ess,'jacobian_bound':125/64,
        'raw_residual_rms':float(np.sqrt(np.mean(d*d))),'raw_residual_max_abs':float(abs(d).max()),
        'antithetic_even_residual_rms':float(np.sqrt(np.mean(d.reshape(-1,2).mean(axis=1)**2))),
        'flow_source_moment':mean,'flow_moment_delta_stderr':paired_stderr(w*(f-mean)) if ess>=20 else None,
        'direct_spatial_source_moment':dm,'direct_moment_delta_stderr':paired_stderr(w*(direct-dm)) if ess>=20 else None,
        'flow_minus_direct':mean-dm,'difference_stderr':paired_stderr(w*(f-mean-direct+dm)) if ess>=20 else None,
        'observed_log_integrand_excess_over_log_bound':float((j-d-np.log(125/64)).max()),
        'status':'FINITE_SAMPLE_DIAGNOSTIC' if ess>=20 else 'DEGENERATE_IMPORTANCE_WEIGHTS'}

def main():
    ap=argparse.ArgumentParser()
    ap.add_argument('--side',type=int,default=3)
    ap.add_argument('--samples',type=int,default=64)
    ap.add_argument('--betas',type=float,nargs='+',default=[1e4,1e6,1e8])
    ap.add_argument('--seed',type=int,default=202611211)
    ap.add_argument('--output',type=Path,required=True)
    args=ap.parse_args();start=time.monotonic()
    assert args.side>=3 and args.samples>0 and min(args.betas)>0
    p={k:v for k,v in vars(args).items() if k!='output'};p['depth']=2;p['alpha']=4
    model=haar.Tangent(p['side'],2,[0]*4,4.);source=(0,1,0,0,0)
    cols,cov,res=reserve.covariance_columns(model,[source],True)
    c=float(cov[0,0]);columns=[x[...,0] for x in cols];rate=9/(25*c)
    assert c>0 and res<1e-10
    rng=np.random.default_rng(p['seed']);out={str(b):[] for b in args.betas}
    checks={'covariance_imaginary_residual':res,'source_covariance':c,'source_rate':rate,
        'maximum_inverse_residual':0.,'maximum_group_norm_residual':0.,'maximum_quadratic_cancellation_residual':0.}
    checks['scalar_haar_change_of_variables_residuals']={}
    for degree,expected in [(0,1.),(1,0.),(2,.25),(3,0.),(4,.125)]:
        value,error=quad(lambda theta:2/np.pi*np.sin(theta)**2*
            ((41*np.cos(theta)-9)/(41-9*np.cos(theta)))**degree*
            (40/(41-9*np.cos(theta)))**3,0,np.pi,epsabs=1e-12,epsrel=1e-12)
        checks['scalar_haar_change_of_variables_residuals'][str(degree)]={
            'residual':abs(value-expected),'quadrature_error_estimate':error}
        assert abs(value-expected)<1e-11
    checks['coefficient_locality']=[]
    period=2*p['side']
    for k,col in enumerate(columns):
        L=col.shape[0]
        positions=np.moveaxis(np.indices((L,)*4),0,-1)/(2**k)
        distance=abs(positions-np.array(source[:4]));distance=np.minimum(distance,period-distance).max(axis=-1)
        checks['coefficient_locality'].append({'layer':k+1,
            'l1_norm':float(np.sum(abs(col)/(4*c))),
            'tail_l1_norm':{str(radius):float(np.sum((abs(col)/(4*c))*(distance>=radius)[...,None]))
                for radius in [1,2,3]}})
    test_rng=np.random.default_rng(2026112102)
    random=haar.random_group((20,),test_rng);eye=np.eye(3);h=1e-6;J=[]
    for u in random:
        q=mobius(u);der=[]
        for axis in eye:
            delta=(mobius(haar.qmul(expq(h*axis),u))-mobius(haar.qmul(expq(-h*axis),u)))/(2*h)
            der.append(haar.qmul(delta,haar.star(q))[1:])
        jac=abs(np.linalg.det(np.array(der).T));actual=(40/(41-9*u[0]))**3;J.append(abs(jac-actual))
    checks['maximum_tangent_jacobian_residual']=max(J);assert max(J)<1e-7
    e=(slice(0,None,2),slice(1,None,2),slice(0,None,2),slice(0,None,2),0)
    for i in range(args.samples):
        draws,energy,_=haar.gaussian_draw(model,model,rng);amp=draws[0]
        if i==0:
            haar.exact_controls(model,amp,rng)
            shifted=[a+col[...,None]*amp[0][source]/(4*c) for a,col in zip(amp,columns)]
            error=abs(reserve.gaussian_energy(model,shifted)-energy-rate*.5*np.sum(shifted[0][source]**2))
            checks['maximum_quadratic_cancellation_residual']=error;assert error<1e-7
        for bs in out:
            beta=float(bs);pair=[]
            for k,sign in enumerate([1,-1]):
                parent,fields,jac,inside=haar.group_fields(p['side'],[0]*4,[sign*a for a in amp],beta**(-.5))
                baseline,_=haar.cost_of_fields(parent,fields,beta,4.)
                logweight=float(-baseline+energy+jac) if inside else None
                transformed=transform(fields,columns,c,source)
                if i==0:
                    current=transformed[0]
                    loop=haar.qmul(haar.qmul(haar.qmul(current[0,0,0,0,0],current[1,0,0,0,1]),
                        haar.star(current[0,1,0,0,0])),haar.star(current[0,0,0,0,1]))
                    residual=float(abs(loop-haar.star(current[source])).max())
                    checks['transformed_physical_plaquette_residual']=residual
                    assert residual<1e-12
                newcost,_=haar.cost_of_fields(parent,transformed,beta,4.)
                selected=transformed[0][source]
                F=.5*np.sum((selected-np.array([1.,0,0,0]))**2)
                delta=float(newcost-baseline-rate*beta*F)
                lj=3*np.log(40/(41-9*fields[0][source][0]))
                assert lj<=np.log(125/64)+1e-13
                direct=beta*.5*np.sum((fields[0][e]-np.array([1.,0,0,0]))**2,axis=-1)
                if i==0:
                    recovered=transform(transformed,columns,c,source,True)
                    inv=max(float(abs(a-b).max()) for a,b in zip(fields,recovered))
                    checks['maximum_inverse_residual']=max(checks['maximum_inverse_residual'],inv);assert inv<1e-12
                    unit=max(float(abs(np.sum(a*a,axis=-1)-1).max()) for a in transformed)
                    checks['maximum_group_norm_residual']=max(checks['maximum_group_norm_residual'],unit);assert unit<1e-12
                    no_old=list(transformed);no_old[1]=fields[1]
                    nocost,_=haar.cost_of_fields(parent,no_old,beta,4.)
                    checks.setdefault('wrong_flow_without_older_response',{})[bs]=float(nocost-baseline-rate*beta*F)
                pair.append({'log_weight':logweight,'cost_source_residual':delta,
                    'log_jacobian':float(lj),'direct_source_spatial_mean':float(np.exp(logsumexp(rate*direct)-np.log(direct.size)))})
            out[bs].append(pair)
        if i==0 or (i+1)%8==0:
            report={'scope':__doc__,
                'parameters':p,'flow_pairs':i+1,'checks':checks,'rows':out,'summary':{b:summarize(x) for b,x in out.items()},
                'source_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),'dependencies':{q.name:hashlib.sha256(q.read_bytes()).hexdigest() for q in [BASE/'averaged_haar_importance.py',BASE/'averaged_haar_reserve.py',BASE/'averaged_nonlinear_diagnostic.py']},'elapsed_seconds':time.monotonic()-start,
                'limits':['No rigorous nonlinear error, unsampled-tail or volume-uniform bound',
                    'No identification with the full completed nonlinear reference',
                    'Haar Jacobian and full source transport identity not yet formalized here',
                    'No actual generated-law reserve or iteration gate is discharged']}
            args.output.write_text(json.dumps(report,indent=2)+'\n')
            print(json.dumps({'pairs':i+1,'seconds':time.monotonic()-start,'summary':report['summary']}),flush=True)

if __name__=='__main__':main()
