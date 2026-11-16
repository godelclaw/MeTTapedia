"""Replay signed geometric feedback with the original heat and thresholds.

The Born-prefix transfer is analytic. Frozen Galerkin fields, clipping
quadrature and operator fixtures are not continuum error enclosures.
No velocity evolution or reserve is restarted by this observer.
Snapshot mode assumes the Kida--Pelz datum encoded by ReflectionFlow;
the provenance of legacy files without an initial-state array is external.
"""
import argparse
import json
import numpy as np
from full_history import cross
from kida_pelz_symmetry import ReflectionFlow
from critical_joint_replay import generated_fields, reflection_observation


def exact_born():
    import sympy as s
    import mixed_parent_action as f
    import freeflight_critical as fc
    from generated_curl_critical import datum,inner
    c=s.symbols('c',real=True);u=datum(c);V,p=f.source(u);eta=f.curl(V)
    A=[[{},{}],[{},{}]]
    for k,value in eta[2].items():
        kx,ky,_=k;kh2=kx*kx+ky*ky
        if not kh2:continue
        for i,j,n in [(0,0,-kx*ky),(0,1,-ky*ky),(1,0,kx*kx),(1,1,kx*ky)]:
            A[i][j][k]=s.Rational(n,kh2)*value
    coarse=s.factor(sum(inner([f.times(eta[i],A[i][j])],[eta[j]]) for i in range(2) for j in range(2)))
    total=s.factor(inner(eta,fc.mv(fc.grad(V),eta)));defect=s.factor(total-coarse)
    f.zero(total-c*c*(5*c*c+26)/64,'the preserved complete Born source work')
    f.zero(coarse-c*c*(2*c**4-5*c*c+14)/320,'same-axis coarse Hodge contribution')
    f.zero(defect-c*c*(58+15*c*c-c**4)/160,'the complete geometric feedback coefficient')
    I=s.simplify(defect.subs(c,s.Rational(1,4)))
    D=s.simplify(f.energy(eta,1).subs(c,s.Rational(1,4)))
    f.zero(I-s.Rational(15087,655360),'positive actual first-generated feedback')
    f.zero(D-s.Rational(1707,512),'all early generated diffusion is retained')
    original=f.curl(u)[2]
    f.zero(sum(value*s.I**k[2] for k,value in original.items())+1,
           'the original normal maximum is at least one before the birth interval')
    f.zero(defect.subs(c,5)+30,'the same family also permits negative feedback; keep its sign')
    t,S,a,nu,volume=s.symbols('t S a nu volume',positive=True)
    lower=volume*a*I*S**4/8-nu*volume*a*D*S**3/3
    chosen=3*I*S/(16*D)
    f.zero(lower.subs(nu,chosen)-volume*a*I*S**4/16,'positive complete prefix includes all initial diffusion debt')
    f.need(chosen/S<1,'the selected positive viscosity lies in the uniform local interval range for S<=1')
    source_radius_squared=max(sum(j*j for j in k) for row in V for k in row)
    f.need(2*source_radius_squared*chosen/S<1,
           'the entire first source lies below kstar for S<=1, using original M1>=1/2')
    C=s.symbols('C',positive=True)
    upper_fine=C*S**5-chosen*volume*a*D*S**3/12
    f.zero(upper_fine-(C*S**5-volume*a*I*S**4/64),
           'the same birth has negative true fine excess for sufficiently small S')
    x,y,z=s.symbols('x y z',real=True)
    omega0=3*s.cos(z)*(s.sin(y)*s.sin(3*x)+s.sin(x)*s.sin(3*y))-2*s.sin(x)*s.sin(y)*s.cos(3*z)
    f.zero(omega0.subs({x:s.pi/2,y:s.pi/2,z:0})+8,'Kida original normal bound eight is attained')
    return {'Born_coarse':str(coarse),'Born_feedback':str(defect),'Born_total':str(total),
        'normalization':'Born coefficients and D0 are normalized spatial means; physical work and diffusion both multiply by V=(2pi)^3',
        'positive_feedback_at_c_1_over_4':str(I),'full_diffusion_coefficient':str(D),
        'positive_viscosity':str(chosen),'uniform_local_input':'choose S<=S0(u0,delta) so Rdef>=V a_delta I t^3/2, Deta<=2V a_delta D t^2 and clipping is inactive; S0 independent of 0<nu<=1',
        'actual_prefix_conclusion':'integral_0^S[Rdef-nu Deta/2]>=V a_delta I S^4/16>0 at the stated positive viscosity',
        'first_generated_maximum_squared_frequency':source_radius_squared,
        'fine_scope':'at kstar=sqrt(M1/nu), the finite first-generated source is coarse for small S; high strain=O(t^2), so its complete fine excess is negative on the same sufficiently small prefix',
        'pressure_modes':len(p),'Kida_original_normal_maximum':'8, from the three displayed trigonometric terms and the attaining point',
        'scope':'analytic actual NS local-prefix counterexample to free feedback ONLY; a finite original allowance, the coarse-bank price and arbitrary-data regularity are not refuted'}


def reflection_slots(m,state,time,delta):
    obs=reflection_observation(m,state,time,delta)
    bh,r2,work,diffusion=obs[:4];del obs
    wh=-cross(m.k,bh);eta=m.decode_vector(wh,m.vorticity_parities)
    a=1.5/(delta*delta+r2)**.25;kx,ky,kz=m.k
    inv=np.divide(1,kx*kx+ky*ky,out=np.zeros_like(kx),where=kx*kx+ky*ky>0)
    eta1,eta2,zeta=eta;weightdiff=a*(eta1*eta1-eta2*eta2);weightcross=a*eta1*eta2
    clipped=np.clip(zeta,-16.,16.);lowhat=m.encode(clipped,m.vorticity_parities[2])
    reconstructed=m.decode(lowhat,m.vorticity_parities[2])
    nyquist_loss=float(np.linalg.norm(reconstructed-clipped)/max(np.linalg.norm(clipped),1e-300))
    del reconstructed,clipped
    def hc(hat):
        out=weightdiff*m.decode(kx*ky*inv*hat,(0,0,0))
        out+=weightcross*m.decode((kx*kx-ky*ky)*inv*hat,(1,1,0))
        return out
    low=hc(lowhat);high=hc(wh[2]-lowhat);del lowhat,weightdiff,weightcross
    ehat=kz*bh[2];e=m.decode(ehat,(0,0,0))
    div=-a*eta1*eta1*m.decode(kx*kx*inv*ehat,(0,0,0))
    div+=2*a*eta1*eta2*m.decode(kx*ky*inv*ehat,(1,1,0))
    div-=a*eta2*eta2*m.decode(ky*ky*inv*ehat,(0,0,0))
    d1=m.decode(-kz*bh[0],(1,0,1));d2=m.decode(-kz*bh[1],(0,1,1))
    tilt=2*a*zeta*(eta1*d1+eta2*d2);compression=a*zeta*zeta*e
    total=low+high+div+tilt+compression
    error=float(np.max(np.abs(total-work)));scale=max(1.,float(np.max(np.abs(work))))
    if error>1e-9*scale:raise ArithmeticError('complete same-field feedback reconstruction failed')
    volume=m.area;integral=lambda f:float(volume*np.sum(f))
    rows={'coarse':integral(low),'normal_excess':integral(high),'horizontal_divergence':integral(div),
          'tilting':integral(tilt),'compression':integral(compression),'self_work':integral(work)}
    rows['feedback']=sum(rows[k] for k in ['normal_excess','horizontal_divergence','tilting','compression'])
    rows['half_diffusion']=.5*m.viscosity*integral(diffusion)
    rows['feedback_half_excess']=rows['feedback']-rows['half_diffusion']
    rows['total_half_excess']=rows['self_work']-rows['half_diffusion']
    # This is a prescribed cutoff from the original analytic upper bound 10.
    # It is not an inferred value of the exact original gradient supremum.
    cutoff=np.sqrt(10./m.viscosity);highstrain=bh*(m.ksq>cutoff**2)
    finework=np.zeros_like(work)
    for i in range(3):
        for j in range(3):
            parity=list(m.velocity_parities[i]);sign=1 if parity[j] else -1;parity[j]=1-parity[j]
            g=m.decode(sign*m.k[j]*highstrain[i],tuple(parity))
            finework+=a*eta[i]*eta[j]*g
    rows.update({'prescribed_original_frequency_cutoff':cutoff,'cutoff_initial_strain_upper_bound':10.,
        'fine_strain_work':integral(finework),'fine_strain_half_excess':integral(finework)-rows['half_diffusion'],
        'spectral_coarse_work':rows['self_work']-integral(finework),
        'cutoff_scope':'one prescribed original-data cutoff, not a claim to have computed the exact M1 or an intermediate-cutoff supremum'})
    Zb=float(volume*np.sum(m.ksq*np.sum(bh*bh,axis=0)))
    Zu=float(volume*np.sum(m.ksq*np.sum(state*state,axis=0)))
    def l4(v):return float((volume*np.sum(v*v*v*v))**.25)
    rows.update({'generated_enstrophy':Zb,'source_clock':Zu+Zb,
        'normal_excess_L4':l4(np.maximum(np.abs(zeta)-16.,0.)),
        'axis_compression_L4':l4(e),'axis_horizontal_derivative_L4':float((volume*np.sum((d1*d1+d2*d2)**2))**.25),
        'normal_maximum':float(np.max(np.abs(zeta))),'normal_excess_volume_fraction':float(np.mean(np.abs(zeta)>16.)),
        'normal_excess_recipient_work':integral(high*(np.abs(zeta)>16.)),
        'clipping_dropped_nyquist_relative_L2':nyquist_loss,'pointwise_split_max_error':error,
        'scope':'one frozen field; signed contributions, not accumulated history or a PDE enclosure'})
    return rows


def full_slots(m,state,time,delta):
    # Independent complex full-cube operator check, at the same midpoint grid.
    n=m.n;phase=np.exp(1j*np.sum(m.k,axis=0)*np.pi/n)
    bh=generated_fields(m,state,time)*phase;omega=1j*cross(m.k,bh)
    decode=lambda v:m.ifft(v).real
    eta=decode(omega);a=1.5/(delta*delta+np.sum(eta*eta,axis=0))**.25
    kx,ky,kz=m.k;inv=np.divide(1,kx*kx+ky*ky,out=np.zeros_like(kx),where=kx*kx+ky*ky>0)
    p,q,zeta=eta;hat=m.fft(np.clip(zeta,-16.,16.))
    # The reflection basis discards sine Nyquist modes; compare identical spaces.
    hat[np.any(np.abs(m.k)==n/2,axis=0)]=0
    def hc(v):return a*((p*p-q*q)*decode(-kx*ky*inv*v)+p*q*decode((kx*kx-ky*ky)*inv*v))
    low=hc(hat);high=hc(omega[2]-hat);ehat=1j*kz*bh[2];e=decode(ehat)
    div=-a*(p*p*decode(kx*kx*inv*ehat)+2*p*q*decode(kx*ky*inv*ehat)+q*q*decode(ky*ky*inv*ehat))
    d=decode(1j*kz*bh);tilt=2*a*zeta*(p*d[0]+q*d[1]);compression=a*zeta*zeta*e
    work=np.zeros_like(p)
    for i in range(3):
        for j in range(3):work+=a*eta[i]*eta[j]*decode(1j*m.k[j]*bh[i])
    integral=lambda f:float((2*np.pi)**3*np.mean(f))
    return {'coarse':integral(low),'normal_excess':integral(high),'horizontal_divergence':integral(div),
            'tilting':integral(tilt),'compression':integral(compression),'self_work':integral(work)}


def gaussian_repair_check():
    import sympy as s
    import mixed_parent_action as f
    v=s.Matrix(s.symbols('v0:3',real=True));l=s.Matrix(s.symbols('l0:3',real=True));eta=v+l
    Gh=s.Matrix(3,3,s.symbols('h0:9',real=True));Gl=s.Matrix(3,3,s.symbols('g0:9',real=True))
    ae,av=s.symbols('ae av',positive=True)
    total=ae*eta.dot((Gl+Gh)*eta)
    split=ae*eta.dot(Gl*eta)+ae*(l.dot(Gh*eta)+v.dot(Gh*l))+(ae-av)*v.dot(Gh*v)+av*v.dot(Gh*v)
    f.zero(total-split,'the existing low-slot algebra needs no idempotent projector')
    A11,A12,A21,A22,c1,c2,d1,d2,e=s.symbols('A11 A12 A21 A22 c1 c2 d1 d2 e',real=True)
    G=s.Matrix([[A11,A12,d1],[A21,A22,d2],[c1,c2,e]])
    highcurl=s.Matrix([c2-d2,d1-c1,A21-A12]);full=highcurl+l;h=full[:2,0]
    naive=(h.T*G[:2,:2]*h)[0]+2*full[2]*h.dot(s.Matrix([d1,d2]))+full[2]**2*e
    correction=full[2]*s.Matrix([c1-d1,c2-d2]).dot(l[:2,0])
    f.zero(full.dot(G*full)-naive-correction,'using full curl with high strain creates a real mixed fee')
    f.zero(s.Rational(3,2)*s.sqrt(8)-3*s.sqrt(2),'uniform original geometric high-field coefficient')
    r,sigma=s.symbols('r sigma',positive=True)
    integral=4*s.pi*s.integrate(r**4*s.exp(-2*sigma*r*r),(r,0,s.oo))
    f.zero(integral-3*s.pi**s.Rational(3,2)/(2**s.Rational(7,2)*sigma**s.Rational(5,2)),
           'the whole-space known low-field bound is finite from original data')
    return {'fixed_filter':'H=exp(sigma Delta), P=I-H, sigma=nu/M1 for M1>0, fixed before the history',
        'shared_fields':'bl=H b, bh=P b, l=curl bl, v=curl bh; use v, not full eta, in the pure-high block identity',
        'known_low_fee':'sum of mixed/low/weight costs <=5 a_delta M_sigma Zeta, by the existing low-slot argument',
        'known_geometric_fee':'clipping full zeta at 2M0 then applying P gives ||P zeta_lo||infinity<=4M0 and L2<=sqrt(Zeta); |Rgeo_high|<=3sqrt(2) C4 sqrt(M1) Zeta',
        'single_known_bank':'Jknown=(5a_delta M_sigma+3sqrt(2)C4 sqrt(M1))[2E0/nu-integral Zeta]>=0',
        'remaining':'integral[Rfine3D-(nu/2)Deta]<=Kfine3D(u0,nu,Horizon), with the complete full-generated diffusion retained',
        'Rfine3D':'high-field block feedback: Hcurl(P zeta_hi)-Hdiv(partial_3 bh_3), high axis derivatives, and the SAME curl v',
        'uniformity':'heat has L-infinity norm1, P has L-infinity norm<=2 and L2 norm<=1; no uniform sharp-ball L4 multiplier is assumed',
        'scope':'analytic conditional transfer to the existing continuation consumer, NOT an original-data bound for the remaining fine3D history'}


def check():
    from kida_pelz_history import KidaPelzFlow
    n=48;nu=.001;time=.3;delta=10.
    ref=ReflectionFlow(n,nu,[]);full=KidaPelzFlow(n,nu,[])
    def fixture(m):return m.initial+5*(m.rhs(m.initial)[0]+nu*m.ksq*m.initial)
    one=reflection_slots(ref,fixture(ref),time,delta);two=full_slots(full,fixture(full),time,delta)
    errors={k:abs(one[k]-two[k]) for k in two}
    if max(errors.values())>1e-8*max(1.,*(abs(v) for v in two.values())):
        raise ArithmeticError('independent full/reflection geometric slots differ')
    if one['normal_excess_volume_fraction']<=0:raise ArithmeticError('operator fixture must activate the original clipping threshold')
    return {'exact':exact_born(),'gaussian_repair':gaussian_repair_check(),'independent_full_reflection_errors':errors,
        'operator_fixture':one,'fixture_scope':'solenoidal tangent-field operator test, not an evolved NS history'}


def snapshot(path,delta,oversample):
    with np.load(path,allow_pickle=False) as data:
        cfg=json.loads(str(data['configuration']));state=data['velocity'].copy();time=float(data['time'])
    if cfg.get('backend')!='reflections':raise ValueError('a preserved Kida reflection snapshot is required')
    if cfg['n']<8 or cfg['n']%2 or not np.isfinite(time) or time<0 or not np.isfinite(cfg['viscosity']) or cfg['viscosity']<=0:
        raise ValueError('even grid, nonnegative finite time and positive finite viscosity required')
    m=ReflectionFlow(cfg['n'],cfg['viscosity'],[])
    if state.shape!=m.initial.shape:raise ValueError('snapshot shape')
    E0=2*m.energies(m.initial)[0];base_energy=2*m.energies(state)[0]
    if oversample==2:
        fine=ReflectionFlow(2*m.n,m.viscosity,[]);side=m.reduced_n
        def pad(v):
            out=np.zeros((3,2*side,2*side,2*side));out[:,:side,:side,:side]=2**1.5*v
            return out
        fine.initial=pad(m.initial);state=pad(state);m=fine
    energy_error=abs(2*m.energies(state)[0]-base_energy)
    if energy_error>1e-10*max(1,E0):raise ArithmeticError('same-field embedding changed kinetic energy')
    initial_error=abs(2*m.energies(m.initial)[0]-E0)
    if initial_error>1e-10*max(1,E0):raise ArithmeticError('same-field embedding changed the original heat datum')
    out=reflection_slots(m,state,time,delta)
    out.update({'n_original':cfg['n'],'n_observation':m.n,'oversampling_factor':oversample,'time':time,
        'viscosity':m.viscosity,'delta_original':delta,'original_normal_maximum':8.,'normal_threshold_original':16.,
        'recorded_maximum_step':cfg['step'],'same_field_embedding_energy_error':energy_error,'original_embedding_energy_error':initial_error,
        'same_original_reference':True,'new_NS_evolution':False})
    return out


if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--check',action='store_true');parser.add_argument('--checkpoint')
    parser.add_argument('--delta',type=float,default=10.);parser.add_argument('--oversample',type=int,choices=[1,2],default=1)
    args=parser.parse_args()
    if not np.isfinite(args.delta) or args.delta<=0:parser.error('positive finite original regularizer required')
    if args.check:out=check()
    elif args.checkpoint:out=snapshot(args.checkpoint,args.delta,args.oversample)
    else:parser.error('supply --check or --checkpoint')
    print(json.dumps(out,indent=2,sort_keys=True,allow_nan=False))
