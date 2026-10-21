#!/usr/bin/env python3
"""Finite-volume Haar importance sampling using the complete coupled tangent.

Actual four-dimensional SU(2) ordered connector paths, all 49 free links per
cell, every soft kernel normalizer, finest Wilson action once, and the exact
exponential-chart Haar Jacobian are retained. Gaussian sampling uses all
conditional Schur factors. No volume-uniform theorem is inferred from sampling.
The proposal precision is normalized so the classical tangent is one half
of its quadratic form. Three real Gaussian colors are sampled. The two
charged colors contribute one complete complex determinant. The omitted
constant Haar chart factors cancel only between the equal-dimensional
background and reference integrals; the variable Jacobian is retained.

Statistical errors are diagnostics, not certified interval enclosures.
Observed effective sample sizes do not control unsampled rare tails. The
side is at least three; depth counts actual elimination steps. Requires
numpy, scipy and autograd, as does averaged_nonlinear_diagnostic.py.
"""
from pathlib import Path
import argparse,importlib.util,itertools,json,hashlib,time,math
import numpy as np
from scipy.linalg import solve_triangular
from scipy.special import ive,logsumexp
import scipy,platform,importlib.metadata

BASE=Path(__file__).parent

def module(name,p):
 s=importlib.util.spec_from_file_location(name,p);m=importlib.util.module_from_spec(s);s.loader.exec_module(m);return m

nonlin=module('averaged_nonlinear_diagnostic',BASE/'averaged_nonlinear_diagnostic.py')
nonlin.anp=np
bits=np.array(list(itertools.product([0,1],repeat=4)))
index={tuple(e):i for i,e in enumerate(bits)}
tree=[]
for eps in bits[1:]:
 mu=max(np.flatnonzero(eps));origin=eps.copy();origin[mu]-=1
 tree.append(4*index[tuple(origin)]+mu)
free=np.array([i for i in range(64) if i not in tree])
assert len(set(tree))==15 and len(free)==49

def cell_operators(p,angle):
    zeta=np.exp(2j*np.array(angle));shifts=[]
    for mu in range(4):
        s=np.zeros((16,16),complex)
        for row,eps in enumerate(bits):
            nxt=eps.copy();nxt[mu]=(nxt[mu]+1)%2
            s[row,index[tuple(nxt)]]=np.exp(1j*p[mu]) if eps[mu] else 1
        shifts.append(s)
    ds=[zeta[mu]*shifts[mu]-np.eye(16) for mu in range(4)]
    curl=[]
    for mu in range(4):
        for nu in range(mu+1,4):
            c=np.zeros((16,64),complex);c[:,mu::4]=-ds[nu];c[:,nu::4]=ds[mu];curl.append(c)
    curl=np.concatenate(curl,axis=0)
    q=np.zeros((4,64),complex);cm=np.zeros(64,complex)
    for eps in bits:
        prefix=np.zeros(4,int)
        for mu in range(4):
            if eps[mu]:
                cm[4*index[tuple(prefix)]+mu]+=np.prod(zeta**prefix)/16
                prefix[mu]+=1
    for mu in range(4):
        weights=np.prod(zeta[None,:]**bits,axis=1)/16
        q[mu,mu::4]=weights@(np.eye(16)+zeta[mu]*shifts[mu])
        q[mu]-=(zeta[mu]**2*np.exp(1j*p[mu])-1)*cm
    return curl.conj().T@curl,q


axes=(0,1,2,3)
SCRIPT_HASH=hashlib.sha256(Path(__file__).read_bytes()).hexdigest()
DRAW_CHECKS={"maximum_quadratic_relative_residual":0.,"maximum_neutral_imaginary_residual":0.}
qmul=nonlin.quaternion_mul
star=nonlin.quaternion_star

def embed(x,L):
 out=np.zeros((2*L,)*4+(4,),dtype=x.dtype)
 for i,e in enumerate(free):
  eps=bits[e//4];mu=e%4
  out[tuple(slice(int(v),None,2) for v in eps)+(mu,)]=x[...,i]
 return out

class Tangent:
 def __init__(self,side,depth,theta,alpha):
  self.side,self.depth,self.theta,self.alpha=side,depth,np.asarray(theta),float(alpha)
  self.levels={};self.logdet=0.;self.diag=dict(ward=0.,hermitian=0.,min_cholesky_pivot=1e100)
  started=time.monotonic()
  for k in range(depth,0,-1):
   L=side*2**(k-1);shape=(L,)*4;angle=self.theta/(side*2**k)
   W=np.empty(shape+(49,49),complex);R=np.empty(shape+(49,4),complex)
   Q=np.empty(shape+(4,49),complex);K=np.empty(shape+(4,4),complex);ld=[]
   for ii in itertools.product(range(L),repeat=4):
    p=2*np.pi*np.array(ii)/L
    m,q=cell_operators(p,angle);q=q[:,free]
    if k<depth:
     previous=self.levels[k+1]['K'];ks=np.array([previous[tuple(np.array(ii)+L*eps)] for eps in bits])
     # Fourier alias-to-parity transformation; phases and 1/16 stay explicit.
     phase=np.exp(1j*bits@(p/2))[:,None]*((-1.)**(bits@bits.T))/4
     m=np.einsum('ea,amn,fa->emfn',phase,ks,phase.conj(),optimize=True).reshape(64,64)
    m=m[np.ix_(free,free)];H=m+alpha*q.conj().T@q
    self.diag['hermitian']=max(self.diag['hermitian'],float(abs(H-H.conj().T).max()))
    H=(H+H.conj().T)/2;chol=np.linalg.cholesky(H)
    self.diag['min_cholesky_pivot']=min(self.diag['min_cholesky_pivot'],float(chol.diagonal().real.min()))
    w=solve_triangular(chol.conj().T,np.eye(49),lower=False,check_finite=False)
    r=alpha*w@w.conj().T@q.conj().T
    K0=alpha*np.eye(4)-alpha*q@r;K0=(K0+K0.conj().T)/2
    d=np.exp(1j*(p+4*angle))-1
    self.diag['ward']=max(self.diag['ward'],float(np.linalg.norm(K0@d)))
    W[ii],R[ii],Q[ii],K[ii]=w,r,q,K0
    ld.append(float(2*np.log(chol.diagonal().real).sum()))
   self.logdet+=math.fsum(ld)
   self.levels[k]=dict(L=L,W=W,R=R,Q=Q,K=K)
  self.elapsed=time.monotonic()-started

 def draw(self,noises,real=False):
  parent=np.zeros((self.side,)*4+(4,),complex);fields=[];coordinates=[]
  residual=0.
  for k in range(1,self.depth+1):
   item=self.levels[k];L=item['L'];xi=noises[k-1]
   xf=np.einsum('...ij,...j->...i',item['W'],np.fft.fftn(xi,axes=axes,norm='ortho'),optimize=True)
   xf+=np.einsum('...ij,...j->...i',item['R'],np.fft.fftn(parent,axes=axes,norm='ortho'),optimize=True)
   x=np.fft.ifftn(xf,axes=axes,norm='ortho')
   if real:
    residual=max(residual,float(abs(x.imag).max()));x=x.real
   coordinates.append(x);parent=embed(x,L);fields.append(parent)
  if real:assert residual<1e-9,residual
  return fields,coordinates,residual

 def mismatch(self,fields,coordinates):
  parent=np.zeros((self.side,)*4+(4,),complex);value=0.
  for k,(field,x) in enumerate(zip(fields,coordinates),1):
   Q=self.levels[k]['Q'];xf=np.fft.fftn(x,axes=axes,norm='ortho')
   y=np.einsum('...ij,...j->...i',Q,xf,optimize=True)-np.fft.fftn(parent,axes=axes,norm='ortho')
   value+=float(np.vdot(y,y).real);parent=field
  return value

 def curl(self,A):
  k=self.depth;z=np.exp(2j*self.theta/(self.side*2**k));value=0.
  for mu in range(4):
   for nu in range(mu+1,4):
    c=A[...,mu]+z[mu]*np.roll(A[...,nu],-1,axis=mu)-z[nu]*np.roll(A[...,mu],-1,axis=nu)-A[...,nu]
    value+=float(np.vdot(c,c).real)
  return value

def gaussian_draw(reference,background,rng):
 real=[];complex0=[];energy=0.
 for k in range(1,reference.depth+1):
  L=reference.levels[k]['L'];noise=rng.normal(size=(L,)*4+(49,3))
  real.append(noise[...,0]);complex0.append(noise[...,1]+1j*noise[...,2]);energy+=float(np.sum(noise*noise))/2
 neutral,ncoord,res=reference.draw(real,real=True)
 out=[]
 for model in [reference,background]:
  charged,ccoord,_=model.draw(complex0)
  direct=.5*(reference.curl(neutral[-1])+model.curl(charged[-1])+
    reference.alpha*(reference.mismatch(neutral,ncoord)+model.mismatch(charged,ccoord)))
  DRAW_CHECKS['maximum_quadratic_relative_residual']=max(DRAW_CHECKS['maximum_quadratic_relative_residual'],abs(direct-energy)/(1+energy))
  DRAW_CHECKS['maximum_neutral_imaginary_residual']=max(DRAW_CHECKS['maximum_neutral_imaginary_residual'],res)
  assert abs(direct-energy)<2e-8*(1+energy),(direct,energy)
  fields=[np.stack((a,b.real,b.imag),axis=-1) for a,b in zip(neutral,charged)]
  out.append(fields)
 return out,energy,res

def group_fields(side,theta,amplitudes,scale):
 fields=[];logjac=0.;inside=True
 for k,a in enumerate(amplitudes,1):
  v=scale*a;r=np.linalg.norm(v,axis=-1);inside=inside and bool(np.all(r<np.pi))
  if inside:logjac+=float(2*np.log(np.sinc(r/np.pi)).sum())
  q=np.concatenate((np.cos(r)[...,None],np.sinc(r/np.pi)[...,None]*v),axis=-1)
  angle=np.asarray(theta)/(side*2**k)
  bg=np.stack((np.cos(angle),np.sin(angle),np.zeros(4),np.zeros(4)),axis=-1)
  q=qmul(q,bg);q=q/np.linalg.norm(q,axis=-1,keepdims=True)
  fields.append(q)
 angle=np.asarray(theta)/side
 parent=np.zeros((side,)*4+(4,4));parent[...,0]=np.cos(angle);parent[...,1]=np.sin(angle)
 return parent,fields,logjac,inside

def stable_action(q):
 value=0.
 for mu in range(4):
  for nu in range(mu+1,4):
   h=qmul(qmul(qmul(q[...,mu,:],np.roll(q[...,nu,:],-1,axis=mu)),
      star(np.roll(q[...,mu,:],-1,axis=nu))),star(q[...,nu,:]))
   h[...,0]-=1
   value+=float(.5*np.sum(h*h))
 return value

def log_z_minus_radius(x):
 """log(2 I_1(x)/x)-x, continuous at zero, using scaled Bessel values."""
 x=np.asarray(x,dtype=float);out=np.empty_like(x);small=x<=1e-8
 y=x[small]
 out[small]=np.log1p(y*y/8+y**4/192)-y
 y=x[~small]
 out[~small]=np.log(2*ive(1,y)/y)
 if not np.all(np.isfinite(out)):raise FloatingPointError('Scaled Bessel evaluation failed')
 return out

def cost_of_fields(parent,fields,beta,alpha,normalizers=True):
 s=alpha*beta;cost=beta*stable_action(fields[-1]);minimum_mean=1.
 for fine in fields:
  mean=np.asarray(nonlin.quaternion_paths(fine,4));r=np.linalg.norm(mean,axis=-1)
  minimum_mean=min(minimum_mean,float(r.min()))
  gapvec=mean-r[...,None]*parent
  gap=np.divide(.5*np.sum(gapvec*gapvec,axis=-1),r,out=np.zeros_like(r),where=r>0)
  cost+=float(s*gap.sum())
  if normalizers:
   assert s>0
   cost+=float(np.sum(log_z_minus_radius(s*r)-log_z_minus_radius(s)))
  parent=fine
 return cost,dict(minimum_mean=minimum_mean)

def exact_cost(side,theta,amplitudes,scale,beta,alpha,normalizers=True):
 parent,fields,logjac,inside=group_fields(side,theta,amplitudes,scale)
 if not inside:return np.inf,logjac,False,{}
 cost,diag=cost_of_fields(parent,fields,beta,alpha,normalizers)
 return cost,logjac,True,diag

def random_group(shape,rng):
 q=rng.normal(size=tuple(shape)+(4,));return q/np.linalg.norm(q,axis=-1,keepdims=True)

def gauge(field,g):
 return np.stack([qmul(qmul(g,field[...,mu,:]),star(np.roll(g,-1,axis=mu))) for mu in range(4)],axis=-2)

def exact_controls(reference,amplitudes,rng):
 side=reference.side;alpha=reference.alpha;depth=reference.depth;beta=10000.
 center=[]
 for k,a in enumerate(amplitudes,1):
  L=side*2**k;x=np.arange(L).reshape((L,1,1,1,1))
  z=(a[...,1]+1j*a[...,2])*np.exp(-2j*np.pi*x/L)
  center.append(np.stack((a[...,0],z.real,z.imag),axis=-1))
 cr,jr,_,_=exact_cost(side,[0]*4,amplitudes,beta**(-.5),beta,alpha)
 cc,jc,_,_=exact_cost(side,[np.pi,0,0,0],center,beta**(-.5),beta,alpha)
 center_error=abs(cc-cr);jac_error=abs(jc-jr)
 assert center_error<1e-7 and jac_error<1e-9,(center_error,jac_error)
 parent,fields,_,_=group_fields(side,[0]*4,amplitudes,beta**(-.5))
 gc=random_group((side,)*4,rng);transformed_parent=gauge(parent,gc);transformed=[]
 for U in fields:
  L=U.shape[0];gf=random_group((L,)*4,rng);gf[(slice(None,None,2),)*4]=gc
  transformed.append(gauge(U,gf));gc=gf
 changed,_=cost_of_fields(transformed_parent,transformed,beta,alpha)
 gauge_error=abs(changed-cr)
 assert gauge_error<1e-7,(changed,cr,gauge_error)
 return dict(center_cost_residual=center_error,center_jacobian_residual=jac_error,nonabelian_gauge_cost_residual=gauge_error)


def summary(values,D):
 a=np.array(values);ref=a[:,0];bg=a[:,1]
 lr=logsumexp(ref)-np.log(len(ref));lb=logsumexp(bg)-np.log(len(bg))
 ur=np.exp(ref-lr);ub=np.exp(bg-lb);influence=ub-ur
 stderr=float(np.std(influence,ddof=1)/np.sqrt(len(a))) if len(a)>1 else None
 return dict(samples=len(a),gaussian_difference=D,nonlinear_correction=float(-(lb-lr)),
  free_energy=float(D-(lb-lr)),paired_delta_stderr=stderr,
  reference_ess=float(ur.sum()**2/np.sum(ur**2)),background_ess=float(ub.sum()**2/np.sum(ub**2)),
  reference_log_weight_range=[float(ref.min()),float(ref.max())],background_log_weight_range=[float(bg.min()),float(bg.max())],
  low_observed_ess=bool(min(ur.sum()**2/np.sum(ur**2),ub.sum()**2/np.sum(ub**2))<len(a)/2))

def main():
 ap=argparse.ArgumentParser();ap.add_argument('--side',type=int,default=3);ap.add_argument('--depth',type=int,default=1)
 ap.add_argument('--alpha',type=float,default=4.);ap.add_argument('--angle',type=float,default=np.pi/2)
 ap.add_argument('--betas',type=float,nargs='+',default=[1e4,1e5]);ap.add_argument('--samples',type=int,default=16)
 ap.add_argument('--seed',type=int,default=20261021);ap.add_argument('--output',type=Path,required=True)
 args=ap.parse_args()
 assert args.side>=3 and 1<=args.depth and args.alpha>0 and args.samples>0
 assert all(b>0 for b in args.betas)
 start=time.monotonic();theta=[args.angle,0,0,0]
 reference=Tangent(args.side,args.depth,[0,0,0,0],args.alpha)
 print(json.dumps(dict(event='reference_prepared',seconds=reference.elapsed,diagnostics=reference.diag)),flush=True)
 background=Tangent(args.side,args.depth,theta,args.alpha);D=background.logdet-reference.logdet
 print(json.dumps(dict(event='background_prepared',seconds=background.elapsed,diagnostics=background.diag,D=D)),flush=True)
 rng=np.random.default_rng(args.seed);pairs,energy,realres=gaussian_draw(reference,background,rng);checks=[]
 for fields,angles in zip(pairs,[[0]*4,theta]):
  for t in [1e-3,5e-4,2.5e-4]:
   plus=exact_cost(args.side,angles,fields,t,1.,args.alpha,False)[0]
   minus=exact_cost(args.side,angles,fields,-t,1.,args.alpha,False)[0]
   ratio=(plus+minus)/(2*t*t*energy)
   checks.append(dict(theta=angles,t=t,quadratic_ratio=ratio))
  assert abs(ratio-1)<2e-5,(ratio,checks)
 print(json.dumps(dict(event='quadratic_checks',checks=checks,real_residual=realres)),flush=True)
 controls=exact_controls(reference,pairs[0],rng)
 print(json.dumps(dict(event='exact_nonlinear_controls',**controls)),flush=True)
 values={b:[] for b in args.betas}
 def save():
  result=dict(scope=__doc__,parameters={k:v for k,v in vars(args).items() if k!='output'},
   checks=checks,reference_diagnostics=reference.diag,background_diagnostics=background.diag,
   estimates={str(b):summary(v,D) for b,v in values.items() if v},
   source_sha256=SCRIPT_HASH,versions=dict(python=platform.python_version(),numpy=np.__version__,scipy=scipy.__version__,autograd=importlib.metadata.version('autograd')),gaussian_checks=DRAW_CHECKS,exact_nonlinear_controls=controls,
   raw_log_weight_pairs={str(b):v for b,v in values.items()},
   statistical_caution='Observed ESS and delta-method standard errors do not bound unsampled rare tails or establish a volume-uniform inequality.',
   dependency_sha256={str(Path(m.__file__).name):hashlib.sha256(Path(m.__file__).read_bytes()).hexdigest() for m in [nonlin]},
   elapsed_seconds=time.monotonic()-start)
  args.output.write_text(json.dumps(result,indent=2)+'\n')
 for i in range(args.samples):
  fields,energy,_=gaussian_draw(reference,background,rng)
  for beta in args.betas:
   logs=[]
   for amplitudes,angles in zip(fields,[[0]*4,theta]):
    anti=[]
    for sign in [1.,-1.]:
     cost,jac,inside,diag=exact_cost(args.side,angles,amplitudes,sign/np.sqrt(beta),beta,args.alpha)
     anti.append(-cost+energy+jac if inside else -np.inf)
    logs.append(float(np.logaddexp(*anti)-np.log(2.)))
   values[beta].append(logs)
  if i==0 or (i+1)%8==0:
   print(json.dumps(dict(event='estimate',iteration=i+1,elapsed=time.monotonic()-start,
     estimates={str(b):summary(v,D) for b,v in values.items()})),flush=True);save()
 save()
if __name__=='__main__':main()
