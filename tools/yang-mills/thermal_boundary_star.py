"""Original 4D Wilson one-link conditional with a thermal regular boundary.

The full SU(2) Haar integral is retained. Lattice identities and deterministic
cutoff forcing are separate from quadrature diagnostics. This is not a
counterexample to every possible connected-region resummation or to YM.
"""
from pathlib import Path
from datetime import datetime,timezone
from fractions import Fraction
import hashlib,itertools,json,time
import numpy as np
from scipy.integrate import quad
from numpy.polynomial.legendre import leggauss

def mul(a,b):
 a,b=np.asarray(a),np.asarray(b)
 return np.r_[a[0]*b[0]-a[1:]@b[1:],a[0]*b[1:]+b[0]*a[1:]+np.cross(a[1:],b[1:])]
def inv(a):return np.asarray(a)*[1,-1,-1,-1]
def phase(t):return np.array([np.cos(t),np.sin(t),0.,0.])
def cutoff(x):
 x=np.clip(x,0.,1.)
 return (1-x)**5*(1+5*x+15*x*x+35*x**3+70*x**4)
def pair_bad(theta,angle,radial,direction):
 # Stable 1-Re(U q^{+-1}); avoids subtracting nearly equal numbers.
 z=2*np.sin(radial/2)**2
 e=z+(1-z)*2*np.sin(angle/2)**2
 cross=np.sin(radial)*np.sin(angle)*direction
 c2p=2*(e+cross);c2m=2*(e-cross)
 return 1-cutoff((4*c2p/theta**2-1)/3)*cutoff((4*c2m/theta**2-1)/3)
def radial_integral(lam,mark=None):
 upper=min(32.,np.pi*np.sqrt(lam))
 def f(x):
  r=x/np.sqrt(lam)
  w=lam*np.sin(r)**2*np.exp(-2*lam*np.sin(r/2)**2)
  return w if mark is None else w*mark(r)
 return quad(f,0.,upper,epsabs=2e-11,epsrel=2e-11,limit=160)
def conditional(theta,beta,nodes):
 angle=np.arcsin(3*theta/4) # exact formal pair has imaginary part3theta/4
 x,w=leggauss(nodes);c=4+2*np.cos(angle);lam=beta*c
 den,de=radial_integral(lam)
 num,ne=radial_integral(lam,lambda r:float(w@pair_bad(theta,angle,r,x)/2))
 flat,fe=radial_integral(6*beta)
 minimum=4*np.sin(angle/2)**2
 logratio=-beta*minimum+1.5*np.log(6/c)+np.log(den/flat)
 return dict(theta=float(theta),beta=float(beta),p=float(theta*np.sqrt(beta)),
  angular_nodes=nodes,normalized_pair_bad=num/den,
  radial_omitted_tail_envelope=float(np.exp(-2*32**2/np.pi**2)*(32*np.pi**2/4+np.pi**4/(16*32))),
  quadrature_error=(ne+abs(num/den)*de)/den,
  log_partition_over_flat=float(logratio),beta_minimum=float(beta*minimum),
  log_centered_partition_over_flat=float(logratio+beta*minimum),
  exact_pair_chord=float(1.5*theta),staple_chord=float(2*np.sin(angle/2)),
  radial_tail_note='Integral truncated at scaled radius32 or group endpoint. For these beta the universal sin lower bound gives a tail exponentially small in32^2; no interval certificate is claimed.')
def lattice_check(theta):
 L=8;h=np.array([0,1,2,1,0,-1,-2,-1]);angle=np.arcsin(3*theta/4)
 sites=list(itertools.product(range(L),repeat=4));target=((0,0,0,0),1)
 def link(x,mu,v=None):return v if (x,mu)==target and v is not None else phase(angle*h[x[0]] if mu==1 else 0.)
 def step(x,mu):y=list(x);y[mu]=(y[mu]+1)%L;return tuple(y)
 def edges(x,mu,nu):return [(x,mu),(step(x,mu),nu),(step(x,nu),mu),(x,nu)]
 incident=[];boundary_max=0.;max_integer_slope=0
 for x in sites:
  for mu,nu in itertools.combinations(range(4),2):
   es=edges(x,mu,nu)
   if target in es:incident.append(es)
   else:
    value=0.
    for sign,(y,k) in zip([1,1,-1,-1],es):value+=sign*(int(h[y[0]]) if k==1 else 0)
    max_integer_slope=max(max_integer_slope,abs(value))
    boundary_max=max(boundary_max,float(2*abs(np.sin(angle*value/2))))
 assert len(incident)==6 and max_integer_slope==1
 rng=np.random.default_rng(1919);err=0.;minbad=1.
 vectors=[phase(0.),phase(angle),phase(-angle),phase(angle/2),phase(-angle/2)]
 for _ in range(80):
  v=rng.normal(size=4);v/=np.linalg.norm(v);vectors.append(v)
 for v in vectors:
  energy=0.
  for es in incident:
   qs=[link(x,k,v) for x,k in es]
   p=mul(mul(mul(qs[0],qs[1]),inv(qs[2])),inv(qs[3]))
   energy+=1-p[0]
  err=max(err,abs(energy-(6-(4+2*np.cos(angle))*v[0])))
  c2p=np.sum((phase(angle)-v)**2);c2m=np.sum((phase(-angle)-v)**2)
  bad=1-cutoff((4*c2p/theta**2-1)/3)*cutoff((4*c2m/theta**2-1)/3)
  minbad=min(minbad,float(bad))
 return dict(side=L,dimension=4,incident_plaquettes=len(incident),
  all_boundary_plaquettes_integer_slope_at_most=1,
  boundary_chord_max=boundary_max,regular_threshold=theta,
  quaternion_action_identity_residual=err,random_cutoff_min=minbad,
  exact_abelian_background='A1(x)=arcsin(3theta/4)*h(x0), h=(0,1,2,1,0,-1,-2,-1); other directions identity. Every boundary plaquette is identity or phase+-angle.')
def main():
 start=time.monotonic();cases=[(.25,16*p*p) for p in [4,8,16]]
 cases += [((1+b)**2*np.exp(-b/2),np.exp(b)) for b in [16,20,24,28]]
 rows=[]
 for theta,beta in cases:
  low=conditional(theta,beta,32);high=conditional(theta,beta,64)
  high['angular_refinement_difference']=abs(high['normalized_pair_bad']-low['normalized_pair_bad'])
  rows.append(high)
 x=Fraction(7,27);b0=1-(1-x)**5*(1+5*x+15*x*x+35*x**3+70*x**4)
 d=dict(scope=__doc__,utc=datetime.now(timezone.utc).isoformat(),script_sha256=hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
  deterministic_cutoff_constant=str(b0),constant_decimal=float(b0),formal_simpler_constant='1/20',
  lattice=lattice_check(.25),quadrature=rows,seconds=time.monotonic()-start,
  distinction='Conditional pair bad mass is bounded below. Flat-normalized mass retains exp(-beta*minimum); removing that boundary frustration factor is the invalid shortcut. Connected-region bounds retaining the boundary partition factor are not excluded.')
 Path(__file__).with_name('thermal_boundary_star_results.json').write_text(json.dumps(d,indent=2)+'\n')
 print(json.dumps({'lattice':d['lattice'],'rows':[{k:x[k] for k in ['theta','p','normalized_pair_bad','log_partition_over_flat','quadrature_error','angular_refinement_difference']} for x in rows],'seconds':d['seconds']},indent=2))
if __name__=='__main__':main()
