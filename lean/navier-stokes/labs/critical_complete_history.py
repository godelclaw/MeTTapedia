"""Complete original-time critical ledgers for unforced Kida--Pelz probes.

These are finite Fourier--Galerkin numerical tests. Sampled prefix maxima,
resolution warnings and balance residuals are not continuum error bounds
or an original-data payment theorem for arbitrary Navier--Stokes flows.
"""
import argparse
import hashlib
import json
from pathlib import Path
import time as clock
import numpy as np
from full_history import cross
from kida_pelz_symmetry import ReflectionFlow


LABELS=('kinetic_loss','enstrophy_source','enstrophy_loss','self_work','critical_diffusion',
        'reference_work','projection_work','spatial_quadrature_work','direct_entropy_rate',
        'source_clock','velocity_gradient_energy','absolute_projection_work','absolute_spatial_quadrature_work')


class CriticalKidaHistory:
    def __init__(self,n,nu,delta):
        self.model=m=ReflectionFlow(n,nu,[])
        self.nu=nu;self.delta=delta
        off=m.initial*(m.ksq!=11)
        self.initial_off_shell_relative_l2=float(np.linalg.norm(off)/np.linalg.norm(m.initial))
        if self.initial_off_shell_relative_l2>1e-12:
            raise ArithmeticError('the stated original Kida shell is not identified')
        m.initial=m.initial*(m.ksq==11)
        self.initial_energy=2*m.energies(m.initial)[0]
        if abs(self.initial_energy/(6*np.pi**3)-1)>1e-12:
            raise ArithmeticError('original physical energy normalization')
        self.H=m.ifft(m.initial)
        self.W=m.decode_vector(-cross(m.k,m.initial),m.vorticity_parities)
        self.G=np.array([[self.derivative(m.initial[i],m.velocity_parities[i],j)
                          for j in range(3)] for i in range(3)])
        self.DW=np.array([[self.derivative(-cross(m.k,m.initial)[i],m.vorticity_parities[i],j)
                           for j in range(3)] for i in range(3)])
        nu0=m.rhs(m.initial)[0]+nu*m.ksq*m.initial
        self.source0=m.decode_vector(-cross(m.k,nu0),m.vorticity_parities)

    def derivative(self,hat,parity,j):
        p=list(parity);sign=1 if p[j] else -1;p[j]=1-p[j]
        return self.model.decode(sign*self.model.k[j]*hat,tuple(p))

    def entropy(self,u,t):
        m=self.model;b=u-np.exp(-11*self.nu*t)*m.initial
        eta=m.decode_vector(-cross(m.k,b),m.vorticity_parities)
        r2=np.sum(eta*eta,axis=0)
        return float(m.area*np.sum(self.delta**1.5*np.expm1(.75*np.log1p(r2/self.delta**2))))

    def rhs(self,u,t):
        m=self.model;nu=self.nu;c=np.exp(-11*nu*t)
        udot,base,work=m.rhs(u)
        b=u-c*m.initial;bv=m.ifft(b)
        wh=-cross(m.k,b);eta=m.decode_vector(wh,m.vorticity_parities)
        r2=np.sum(eta*eta,axis=0);rho=np.sqrt(self.delta**2+r2);aa=1.5/np.sqrt(rho)
        z=np.zeros_like(eta);ref=c*c*self.source0
        for i in range(3):
            for j in range(3):
                g=self.derivative(b[i],m.velocity_parities[i],j)
                z[i]+=g*eta[j]
                ref[i]+=c*(g*self.W[j]+self.G[i,j]*eta[j]-bv[j]*self.DW[i,j])
        D=np.zeros_like(r2);transport=np.zeros_like(eta)
        for j in range(3):
            de=np.array([self.derivative(wh[i],m.vorticity_parities[i],j) for i in range(3)])
            dot=np.sum(eta*de,axis=0)
            D+=aa*(np.sum(de*de,axis=0)-dot*dot/(2*rho*rho))
            transport+=bv[j]*de
            ref-=c*self.H[j]*de
        source=m.decode_vector(-cross(m.k,udot+nu*m.ksq*u),m.vorticity_parities)
        lap=m.decode_vector(-m.ksq*wh,m.vorticity_parities)
        pairing=lambda v:float(m.area*np.sum(aa*np.sum(eta*v,axis=0)))
        R=pairing(z);RR=pairing(ref);DD=float(m.area*np.sum(D))
        projection=pairing(source-z+transport-ref)
        quadrature=-pairing(transport)+nu*(pairing(lap)+DD)
        Adot=pairing(nu*lap+source)
        closure=Adot+nu*DD-R-RR-projection-quadrature
        if abs(closure)>1e-10*max(1,abs(Adot),abs(RR),nu*DD):
            raise ArithmeticError('the complete instantaneous entropy split does not close')
        Zu=float(m.area*np.sum(m.ksq*np.sum(u*u,axis=0)))
        Zb=float(m.area*np.sum(m.ksq*np.sum(b*b,axis=0)))
        rates=np.array([*base[:3],R,DD,RR,projection,quadrature,Adot,Zu+Zb,Zu,abs(projection),abs(quadrature)])
        return udot,rates,work

    def step(self,u,t,dt):
        a=self.rhs(u,t);b=self.rhs(u+.5*dt*a[0],t+.5*dt)
        c=self.rhs(u+.5*dt*b[0],t+.5*dt);d=self.rhs(u+dt*c[0],t+dt)
        return (u+dt*(a[0]+2*b[0]+2*c[0]+d[0])/6,
                dt*(a[1]+2*b[1]+2*c[1]+d[1])/6,
                max(abs(x[2]) for x in [a,b,c,d]))

    def summary(self,u,t,integral):
        m=self.model;data=dict(zip(LABELS,map(float,integral)))
        A=self.entropy(u,t);I=data['self_work']-.5*self.nu*data['critical_diffusion']
        spent=data['source_clock']
        energy=2*m.energies(u)[0]
        state_b=u-np.exp(-11*self.nu*t)*m.initial
        eta=m.decode_vector(-cross(m.k,state_b),m.vorticity_parities)
        data.update({'time':t,'critical_entropy':A,'signed_critical_cost':I,
            'cost_over_lower_original_strain_clock':I/(2*spent) if spent else 0.,
            'cost_over_upper_original_strain_clock':I/(np.sqrt(10)*spent) if spent else 0.,
            'energy':float(energy),'kinetic_balance_residual':float(energy-self.initial_energy+2*integral[0]),
            'entropy_time_balance_residual':float(A-data['direct_entropy_rate']),
            'full_entropy_balance_residual':float(A+self.nu*data['critical_diffusion']
                -data['self_work']-data['reference_work']-data['projection_work']-data['spatial_quadrature_work']),
            'source_clock_fraction_of_original_cap':spent/(5*self.initial_energy/(2*self.nu)),
            'generated_vorticity_max':float(np.sqrt(np.max(np.sum(eta*eta,axis=0)))),
            'generated_gradient_fraction':float(np.sum(m.ksq*np.sum(state_b**2,axis=0))/
                                                  np.sum(m.ksq*np.sum(u**2,axis=0))),
            'resolution':m.resolution(u)})
        return data


def oversampled_observation(case,u,t):
    from critical_joint_replay import reflection_observation
    m=case.model;fine=ReflectionFlow(2*m.n,case.nu,[]);side=m.reduced_n
    def pad(a):
        out=np.zeros((3,2*side,2*side,2*side))
        out[:,:side,:side,:side]=2**1.5*a
        return out
    fine.initial=pad(m.initial);uf=pad(u)
    if abs(2*fine.energies(uf)[0]-2*m.energies(u)[0])>1e-10*case.initial_energy:
        raise ArithmeticError('orthonormal coefficient embedding changed physical energy')
    def observe(model,state):
        _,r2,R,D,q,_=reflection_observation(model,state,t,case.delta)
        return {'self_work_rate':float(model.area*np.sum(R)),
                'critical_diffusion_rate':float(model.area*np.sum(D)),
                'q_mass':float(model.area*np.sum(q))}
    coarse=observe(m,u);high=observe(fine,uf)
    return {'same_field_base_grid':coarse,'same_field_doubled_grid':high,
        'scope':'spatial quadrature diagnostic for one fixed Galerkin field; not a finer NS evolution'}


def run(n,nu,delta,horizon,maxstep,report_every,maxhigh,emit=None,checkpoint=None):
    case=CriticalKidaHistory(n,nu,delta);m=case.model
    u=m.initial.copy();t=0.;steps=0;integral=np.zeros(len(LABELS));records=[]
    next_report=min(report_every,horizon);maximum=0.;max_work=0.;reason='requested_time'
    started=clock.monotonic();last_heartbeat=started
    while t<horizon-1e-13:
        velocity=m.ifft(u)
        rate=(n/3)*float(np.max(np.sum(np.abs(velocity),axis=0)))
        dt=min(maxstep,.5/max(rate,1e-30),2/(nu*np.max(m.ksq[m.mask])),next_report-t)
        u,inc,work=case.step(u,t,dt);integral+=inc;max_work=max(max_work,work)
        t+=dt;steps+=1
        I=integral[3]-.5*nu*integral[4]
        maximum=max(maximum,I/(2*integral[9]) if integral[9]>0 else 0)
        if not np.all(np.isfinite(u)):raise ArithmeticError('nonfinite NS coefficients')
        if t>=next_report-1e-13:
            report=case.summary(u,t,integral)
            now=case.rhs(u,t)[1]
            report['instantaneous_half_excess']=float(now[3]-.5*nu*now[4])
            report['instantaneous_ratio_using_lower_original_strain']=float((now[3]-.5*nu*now[4])/(2*now[9]))
            reason='resolution_limit' if report['resolution']['high_palinstrophy_fraction']>maxhigh else 'requested_time'
            report.update({'kind':'report','steps':steps,'sampled_max_cost_ratio':maximum,
                'stop_reason':reason if reason=='resolution_limit' or t>=horizon-1e-13 else None})
            records.append(report)
            if emit:emit(report)
            if checkpoint:
                target=Path(checkpoint);temporary=target.with_name(target.name+'.tmp')
                with temporary.open('wb') as stream:
                    np.savez(stream,velocity=u,original_initial=m.initial,integrated=integral,time=t,
                        labels=np.array(LABELS),records=json.dumps(records),sampled_max_cost_ratio=maximum,
                        configuration=json.dumps({'n':n,'viscosity':nu,'delta_original':delta,
                            'horizon':horizon,'maximum_step':maxstep,'report_every':report_every}),
                        source_sha256=hashlib.sha256(Path(__file__).read_bytes()).hexdigest())
                temporary.replace(target)
            if reason=='resolution_limit':break
            next_report=min(next_report+report_every,horizon)
        if emit and clock.monotonic()-last_heartbeat>=30:
            emit({'kind':'progress','time':t,'steps':steps,
                  'signed_critical_cost':float(I),'source_clock':float(integral[9]),
                  'wall_seconds':clock.monotonic()-started})
            last_heartbeat=clock.monotonic()
    oversampling=oversampled_observation(case,u,t)
    return {'configuration':{'n':n,'viscosity':nu,'delta_original':delta,'horizon':horizon,
                'maximum_step':maxstep,'report_every':report_every,'max_high_palinstrophy':maxhigh},
        'initial_off_shell_relative_l2':case.initial_off_shell_relative_l2,
        'initial_energy':float(case.initial_energy),'records':records,
        'maximum_nonlinear_kinetic_work':max_work,'sampled_max_cost_ratio':maximum,
        'stop_reason':reason,'wall_seconds':clock.monotonic()-started,
        'oversampled_final_observation':oversampling,
        'scope':'complete finite Galerkin trajectory; no original-data arbitrary-PDE bound or continuum enclosure'}


def check():
    case=CriticalKidaHistory(48,.001,10.);m=case.model
    u=m.initial+.1*(m.rhs(m.initial)[0]+case.nu*m.ksq*m.initial)
    t=.3;dt=1e-6;udot,rates,_=case.rhs(u,t)
    fd=(case.entropy(u+dt*udot,t+dt)-case.entropy(u-dt*udot,t-dt))/(2*dt)
    if abs(fd-rates[8])>1e-6*max(1,abs(rates[8])):
        raise ArithmeticError('independent original-time entropy derivative')
    N=m.rhs(u)[0]+case.nu*m.ksq*u
    bh=u-np.exp(-11*case.nu*t)*m.initial
    NB=m.rhs(bh)[0]+case.nu*m.ksq*bh
    ef=m.decode_vector(-cross(m.k,N-NB),m.vorticity_parities)
    eta=m.decode_vector(-cross(m.k,bh),m.vorticity_parities)
    rho=np.sqrt(case.delta**2+np.sum(eta*eta,axis=0))
    reference_direct=float(m.area*np.sum(1.5*np.sum(eta*ef,axis=0)/np.sqrt(rho)))
    if abs(reference_direct-rates[5])>1e-9:
        raise ArithmeticError('complete reference source differs from the independent nonlinear source difference')
    a,_,_=case.step(m.initial,0.,.002)
    b,_,_=m.step(m.initial,.002)
    if np.linalg.norm(a-b)>1e-12*np.linalg.norm(b):
        raise ArithmeticError('instrumentation changed the full velocity propagator')
    def short(step):
        u=m.initial.copy();t=0.;integ=np.zeros(len(LABELS))
        for _ in range(round(.1/step)):
            u,di,_=case.step(u,t,step);integ+=di;t+=step
        return case.summary(u,t,integ)
    coarse=short(.004);fine=short(.002)
    if abs(fine['full_entropy_balance_residual'])>1e-6:
        raise ArithmeticError('short complete critical entropy balance')
    return {'original_time_entropy_derivative_error':abs(fd-rates[8]),
        'independent_reference_source_error':abs(reference_direct-rates[5]),
        'coarse_entropy_balance_residual':coarse['full_entropy_balance_residual'],
        'fine_entropy_balance_residual':fine['full_entropy_balance_residual'],
        'critical_work_step_halving_difference':abs(coarse['self_work']-fine['self_work']),
        'critical_diffusion_step_halving_difference':abs(coarse['critical_diffusion']-fine['critical_diffusion']),
        'initial_off_shell_relative_l2':case.initial_off_shell_relative_l2,
        'projection_integral':fine['projection_work'],'quadrature_integral':fine['spatial_quadrature_work'],
        'new_velocity_propagator':False,'scope':'numerical consistency checks, not PDE error bounds'}


if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--check',action='store_true');parser.add_argument('--n',type=int,default=128)
    parser.add_argument('--viscosity',type=float,default=.001);parser.add_argument('--delta',type=float,default=10.)
    parser.add_argument('--time',type=float,default=1.2);parser.add_argument('--step',type=float,default=.004)
    parser.add_argument('--report-every',type=float,default=.1);parser.add_argument('--max-high-palinstrophy',type=float,default=.005)
    parser.add_argument('--output');parser.add_argument('--checkpoint',help='write original-state recovery data at reports')
    a=parser.parse_args()
    if a.check:out=check()
    else:
        if a.n<48 or a.n%2 or any(not np.isfinite(x) or x<=0 for x in [a.viscosity,a.delta,a.time,a.step,a.report_every,a.max_high_palinstrophy]):
            parser.error('an even grid >=48 and positive finite parameters are required')
        out=run(a.n,a.viscosity,a.delta,a.time,a.step,a.report_every,a.max_high_palinstrophy,
                lambda row:print(json.dumps(row,sort_keys=True),flush=True),a.checkpoint)
    if a.output:Path(a.output).write_text(json.dumps(out,indent=2,sort_keys=True,allow_nan=False)+'\n')
    else:print(json.dumps(out,indent=2,sort_keys=True,allow_nan=False))
