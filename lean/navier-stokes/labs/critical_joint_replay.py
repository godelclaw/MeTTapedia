"""Replay joint critical stretching on completed Kida--Pelz snapshots.

The snapshot output is an endpoint Galerkin diagnostic, not an accumulated
history payment or a continuum error enclosure. The exact Gaussian test
calibrates the signed twist formula; its local NS transfer is analytic.
"""
import argparse
import json
from pathlib import Path
import numpy as np
from full_history import cross
from kida_pelz_symmetry import ReflectionFlow


def generated_fields(model, velocity, time):
    heat=model.initial*np.exp(-model.viscosity*time*model.ksq)
    return velocity-heat


def reflection_observation(model, velocity, time, delta):
    b=generated_fields(model,velocity,time)
    wh=-cross(model.k,b)
    w=model.decode_vector(wh,model.vorticity_parities)
    r2=np.sum(w*w,axis=0);rho=np.sqrt(delta*delta+r2)
    z=np.zeros_like(w);g2=np.zeros_like(r2)
    for i in range(3):
        for j in range(3):
            parity=list(model.velocity_parities[i]);sign=1 if parity[j] else -1;parity[j]=1-parity[j]
            g=model.decode(sign*model.k[j]*b[i],tuple(parity))
            z[i]+=g*w[j];g2+=g*g
    a=1.5/np.sqrt(rho)
    work=a*np.sum(w*z,axis=0)
    ratio=np.sum(z*z,axis=0)/(rho**3)
    diffusion=np.zeros_like(r2)
    for j in range(3):
        gradw=[]
        for i in range(3):
            parity=list(model.vorticity_parities[i]);sign=1 if parity[j] else -1;parity[j]=1-parity[j]
            gradw.append(model.decode(sign*model.k[j]*wh[i],tuple(parity)))
        gradw=np.array(gradw);dot=np.sum(w*gradw,axis=0)
        diffusion+=a*(np.sum(gradw*gradw,axis=0)-dot*dot/(2*rho*rho))
    return b,r2,work,diffusion,ratio,g2


def snapshot(checkpoint,delta=10.):
    with np.load(checkpoint,allow_pickle=False) as data:
        config=json.loads(str(data['configuration']));time=float(data['time'])
        velocity=data['velocity'].copy();integrated=data['integrated'].copy()
    if config.get('backend')!='reflections' or not np.isfinite(time) or time<=0:
        raise ValueError('a completed positive-time reflection checkpoint is required')
    n=config['n'];nu=config['viscosity']
    if n%2 or n<8 or not np.isfinite(nu) or nu<=0 or not np.isfinite(delta) or delta<=0:
        raise ValueError('positive viscosity, regularizer and even grid are required')
    model=ReflectionFlow(n,nu,[])
    if velocity.shape!=model.initial.shape or not np.all(np.isfinite(velocity)):
        raise ValueError('checkpoint shape or coefficients do not match the stated grid')
    b,r2,work,diffusion,ratio,g2=reflection_observation(model,velocity,time,delta)
    measure=model.area
    R=float(measure*np.sum(work));D=float(measure*np.sum(diffusion));Q=R-.5*nu*D
    E0=float(measure*np.sum(model.initial**2));E=float(measure*np.sum(velocity**2))
    Zu=float(measure*np.sum(model.ksq*np.sum(velocity**2,axis=0)))
    Zb=float(measure*np.sum(model.ksq*np.sum(b**2,axis=0)))
    result={'n':n,'time':time,'viscosity':nu,'maximum_step_metadata':config['step'],
        'delta_original':delta,'M1_original_upper_bound':10.,'M1_original_lower_bound':4.,'E0':E0,'E':E,
        'B_l2_squared':float(measure*np.sum(b*b)),'Zu':Zu,'Zb':Zb,'Rself':R,'Deta':D,
        'instantaneous_half_excess':Q,'rate_ratio_using_original_upper_bound':Q/(np.sqrt(10)*(Zu+Zb)),
        'rate_ratio_using_original_lower_bound':Q/(2*(Zu+Zb)),
        'generated_vorticity_max':float(np.sqrt(np.max(r2))),
        'generated_vorticity_over_original_bound':float(np.sqrt(np.max(r2))/10),
        'q_mass':float(measure*np.sum(ratio)),
        'q_mass_pointwise_energy_bound':float(2*Zb/(3*np.sqrt(3)*delta)),
        'curl_gradient_relative_error':abs(float(measure*np.sum(r2))/Zb-1),
        'gradient_parseval_relative_error':abs(float(measure*np.sum(g2))/Zb-1),
        'instantaneous_source_clock':Zu+Zb,
        'actual_kinetic_ledger_error':E-E0+2*float(integrated[0]),
        'source_clock_original_cap':5*E0/(2*nu),
        'scope':'endpoint Galerkin diagnostic; no accumulated critical history or continuum enclosure'}
    bins=[]
    for lo,hi in zip([0.,.5,1.,2.,4.,8.],[.5,1.,2.,4.,8.,np.inf]):
        mask=(r2>=(lo*delta)**2)&(r2<(hi*delta)**2)
        mass=float(measure*np.sum(r2[mask]));rw=float(measure*np.sum(work[mask]))
        hd=float(.5*nu*measure*np.sum(diffusion[mask]))
        bins.append({'r_over_delta_lower':lo,'r_over_delta_upper':hi if np.isfinite(hi) else None,
            'volume_fraction':float(np.mean(mask)),'enstrophy':mass,'self_work':rw,
            'positive_work':float(measure*np.sum(np.maximum(work[mask],0))),
            'negative_work':float(measure*np.sum(np.minimum(work[mask],0))),
            'half_diffusion':hd,'signed_excess':rw-hd,
            'work_over_sqrt_M1_enstrophy':rw/(np.sqrt(10)*mass) if mass else None})
    result['joint_bins']=bins;result['resolution']=model.resolution(velocity)
    if max(result['curl_gradient_relative_error'],result['gradient_parseval_relative_error'])>1e-9:
        raise ArithmeticError('independent curl/gradient Parseval checks failed')
    if abs(result['actual_kinetic_ledger_error'])>1e-6*E0:
        raise ArithmeticError('checkpoint original kinetic ledger failed')
    if result['q_mass']>result['q_mass_pointwise_energy_bound']*(1+1e-10):
        raise ArithmeticError('normalized-ratio energy calibration failed')
    if abs(sum(row['self_work'] for row in bins)-R)>1e-10*max(abs(R),1):
        raise ArithmeticError('joint work partition failed')
    return result


def exact_twist_check():
    import sympy as s
    x,y,z,r=s.symbols('x y z r',real=True)
    ell=s.symbols('ell',positive=True)
    q=x*x+y*y+z*z;chi=z*(s.exp(-q)-s.exp(-4*q)/2)
    u=s.Matrix([-x*s.diff(chi,z)-y*s.exp(-q)/2,
                 -y*s.diff(chi,z)+x*s.exp(-q)/2,
                 2*chi+x*s.diff(chi,x)+y*s.diff(chi,y)])
    coords=(x,y,z)
    if s.simplify(sum(s.diff(u[j],coords[j]) for j in range(3)))!=0:
        raise ArithmeticError('exact solenoidal Gaussian datum')
    w=s.Matrix([s.diff(u[2],y)-s.diff(u[1],z),s.diff(u[0],z)-s.diff(u[2],x),s.diff(u[1],x)-s.diff(u[0],y)])
    zero={x:0,y:0,z:0};G=u.jacobian(coords).subs(zero);w0=w.subs(zero)
    lap=s.Matrix([sum(s.diff(a,c,2) for c in coords) for a in w]).subs(zero)
    if w0!=s.Matrix([0,0,1]) or G*w0!=w0 or lap!=-10*w0:
        raise ArithmeticError('complete Gaussian curl, strain and viscous tangent')
    expected=r*z*((14-4*(r*r+z*z))*s.exp(-r*r-z*z)
                    -2*(14-16*(r*r+z*z))*s.exp(-4*(r*r+z*z)))
    if s.simplify(w[1].subs({x:r,y:0})-expected)!=0:
        raise ArithmeticError('exact azimuthal twist')
    theta=s.symbols('theta',real=True)
    angular=s.integrate(s.sin(theta)**3*s.cos(theta)**2,(theta,0,s.pi/2))
    radial=s.integrate(ell*r*(14-4*ell*r*r)*s.exp(-ell*r*r),(r,0,s.oo))
    if s.simplify(3*angular*radial-2)!=0:
        raise ArithmeticError('signed Biot--Savart integral including both radial signs')
    if G[2,2]!=1 or (G*w0+s.Rational(1,100)*lap)[2]!=s.Rational(9,10):
        raise ArithmeticError('full Gaussian pair has positive net strain')
    if 14-2*s.Rational(346,25)*s.Rational(24,25)!=-s.Rational(7858,625):
        raise ArithmeticError('strict anti-twist coefficient on r^2+z^2<=1/100')
    return {'datum':'chi=z(exp(-|x|^2)-exp(-4|x|^2)/2), Gaussian swirl with omega_z(0)=1',
        'near_core_twist_coefficient_upper_bound':'-7858/625 on r^2+z^2<=1/100',
        'net_stretching':1,'vorticity_growth_at_nu_1_over_100':'9/10',
        'scope':'actual unforced smooth local datum; no above-original-threshold or history-payment claim'}


def check():
    from kida_pelz_history import KidaPelzFlow
    n=48;nu=.001;time=.3;delta=10.
    full=KidaPelzFlow(n,nu,[]);ref=ReflectionFlow(n,nu,[])
    def tangent_state(m):
        rhs=m.rhs(m.initial)[0]
        return m.initial+.1*(rhs+nu*m.ksq*m.initial)
    vr=tangent_state(ref);vf=tangent_state(full)
    b,r2,work,diff,ratio,g2=reflection_observation(ref,vr,time,delta)
    bf=generated_fields(full,vf,time)
    phase=np.exp(1j*np.sum(full.k,axis=0)*np.pi/n)
    decode=lambda v:full.ifft(v*phase).real
    wh=1j*cross(full.k,bf);w=decode(wh);rho=np.sqrt(delta*delta+np.sum(w*w,axis=0))
    zz=np.zeros_like(w)
    for i in range(3):
        for j in range(3):zz[i]+=decode(1j*full.k[j]*bf[i])*w[j]
    aa=1.5/np.sqrt(rho);ww=aa*np.sum(w*zz,axis=0);dd=np.zeros_like(rho)
    for j in range(3):
        dw=decode(1j*full.k[j]*wh);dot=np.sum(w*dw,axis=0)
        dd+=aa*(np.sum(dw*dw,axis=0)-dot*dot/(2*rho*rho))
    ff=(2*np.pi)**3/n**3
    one=np.array([ref.area*np.sum(work),ref.area*np.sum(diff),ref.area*np.sum(ratio)])
    two=np.array([ff*np.sum(ww),ff*np.sum(dd),ff*np.sum(np.sum(zz*zz,axis=0)/rho**3)])
    error=float(np.max(np.abs(one-two)))
    if error>1e-10:raise ArithmeticError('independent reflection/full Fourier critical-observer calibration')
    return {'Gaussian':exact_twist_check(),'reflection_full_max_absolute_error':error,
        'calibration_scope':'spatial operator calibration; tangent state is not an evolved history'}


if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--check',action='store_true');p.add_argument('--checkpoint');p.add_argument('--output')
    p.add_argument('--delta',type=float,default=10.)
    a=p.parse_args()
    if a.check:out=check()
    elif a.checkpoint:out=snapshot(a.checkpoint,a.delta)
    else:p.error('supply --check or --checkpoint')
    raw=json.dumps(out,indent=2,sort_keys=True,allow_nan=False)+'\n'
    if a.output:Path(a.output).write_text(raw)
    else:print(raw,end='')
