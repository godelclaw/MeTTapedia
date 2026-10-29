"""Full and resolved NS cost evolutions have opposite signs after smoothing.

Exact finite-denominator spatial Fourier moments certify the initial source
reversal above an original vorticity threshold. The actual smooth NS interval
and reserve identities are analytic in README.md, not new Lean proofs. No
signed full-heat-age payment or arbitrary-data regularity is claimed.
"""
import json
from fractions import Fraction as Q
import sympy as s
import pressure_history_source as f
from caloric_tangent_projection import normalize
from coercive_vorticity_forecast import add,scaled,mean
from critical_direction_action import sine,cross
from cyclic_pressure_history import seed
from symmetric_pressure_core import rotate
from direction_heat_return import heat_at,tensor_divergence,parseval,sqrt_upper,polynomial,polynomial_product,moment,CTX
from pressure_forecast_payment import require,zero
from strain_shape_history import complete_strain_source

z,b=Q(3,4),Q(7)
U=normalize(seed(Q(1)));g={f.ORIGIN:f.QQ_I.one}
for _ in range(5):g=f.mul(g,sine((1,1,0)))
W=[g,f.scale(-1,g),{}];V=add(W,add(rotate(W),rotate(rotate(W))))
u=add(U,V);us=heat_at(u,z)
_,N,p,original=complete_strain_source(u)
_,Ns,ps,resolved=complete_strain_source(us)
N,Ns=normalize(N),normalize(Ns)
w=heat_at(f.curl(u),z);full=heat_at(f.curl(N),z);res=f.curl(Ns);cov=add(full,scaled(Q(-1),res))
tau=[[f.add(heat_at([f.mul(u[i],u[j])],z)[0],f.scale(-1,f.mul(us[i],us[j]))) for j in range(3)] for i in range(3)]
check=f.curl(scaled(Q(-1),tensor_divergence(tau)))
for a,c in zip(check,cov):f.equal(a,c,'all internal covariance modes are retained exactly')

def wiener(a):return sum((Q(str(abs(v.x)))+Q(str(abs(v.y))) for v in a.values()),Q(0))
qcap=sum(wiener(a)**2 for a in w)
require(qcap<b*b,'the full HEATED vorticity is below the ORIGINAL valid threshold')
# Original |omega|<=sqrt3+32sqrt3/(5sqrt5)<7. Prove the final radical bound exactly.
require(Q(32,5)**2<5*Q(3)**2,'32/(5sqrt5)<3, hence original |omega|<4sqrt3<7')
require(4*4*3<7*7,'the original vorticity upper threshold is exact and datum-fixed')
x=s.symbols('x',nonnegative=True)
zero(s.expand(Q(256,3125)-x**4*(1-x)
              -(x-Q(4,5))**2*(x**3+Q(3,5)*x**2+Q(8,25)*x+Q(16,125))),
     'the maximum of sin^4(theta) cos(theta) has a uniform square certificate')
require(qcap<Q(13,2),'the complete heated squared curl has its rational uniform cap')
q=f.dot(w,w);center=Q(13,4);den=b*b+center;rho=center/den
require(den==Q(209,4) and rho==Q(13,209)<Q(1,16),'the exact reciprocal series has a small uniform ratio')
centered=f.add(q,{f.ORIGIN:type(f.ZERO)(-center,0)})
base,shift=polynomial(centered);powers=[(CTX.constant(1),CTX.constant(0))]
for j in range(4):powers.append(polynomial_product(powers[-1],base))
C=[cross(w,[f.diff(a,j) for a in w]) for j in range(3)]
c=f.add(*(f.dot(a,a) for a in C));cmean=Q(str(mean(c)))
require(cmean/(b*b+qcap)>Q(1,25),'the complete spatial directional cost is strictly positive')

def certificate(eta,name):
 DC=[add(cross(eta,[f.diff(a,j) for a in w]),cross(w,[f.diff(a,j) for a in eta])) for j in range(3)]
 h=f.add(*(f.dot(a,d) for a,d in zip(C,DC)));k=f.dot(w,eta);kc=f.mul(k,c)
 H,K=sqrt_upper(parseval(h)),sqrt_upper(parseval(kc))
 I1=I2=Q(0)
 for n,power in enumerate(powers):
  exponent=tuple(n*j for j in shift)
  I1+=(-1)**n*moment(h,power,exponent)/den**(n+1)
  I2+=(n+1)*(-1)**n*moment(kc,power,exponent)/den**(n+2)
 n=len(powers)-1
 err1=rho**(n+1)/(den*(1-rho))
 err2=rho**(n+1)*((n+2)-(n+1)*rho)/(den*den*(1-rho)**2)
 val=2*(I1-I2);error=2*(H*err1+K*err2)
 lo,hi=val-error,val+error
 return dict(name=name,lower=str(lo),upper=str(hi),midpoint_approx=float(val),error_approx=float(error),H_L1_upper=str(H),KC_L1_upper=str(K),series_degree=n),lo,hi

rows=[];bounds={}
for name,eta in [('full',full),('resolved',res),('covariance',cov),('diffusion',[f.lap(a) for a in w])]:
 report,lo,hi=certificate(eta,name);rows.append(report);bounds[name]=(lo,hi)
 # Keep sign decisions exact; displayed rational brackets are produced below.
require(bounds['full'][0]>0,'the entire genuine NS nonlinear source increases the global filtered cost')
require(bounds['resolved'][1]<0,'using only the resolved material source falsely predicts depletion')
require(bounds['covariance'][0]>bounds['full'][1]>0,'internally generated covariance overturns the resolved sign')
# Simple exact rational outward brackets, selected only after enclosing exact moments.
for name,(lo,hi) in bounds.items():
 scale=10**8
 outward_lo=Q((lo*scale).numerator//(lo*scale).denominator,scale)
 outward_hi=Q(-((-hi*scale).numerator//(-hi*scale).denominator),scale)
 require(outward_lo<=lo<=hi<=outward_hi,'the displayed rational brackets are outward')
 rows[[r['name'] for r in rows].index(name)]['outward_bracket']=[str(outward_lo),str(outward_hi)]
for report in rows:
 for key in ['lower','upper','midpoint_approx','error_approx']:report.pop(key)
threshold=max(Q(1),-bounds['diffusion'][0]/bounds['full'][0])
K=threshold.numerator//threshold.denominator+1
require(K*bounds['full'][0]+bounds['diffusion'][0]>0,'positive viscosity is paid at a finite original amplitude')
print(json.dumps({'exact_source_reversal':rows,'original_b_over_A':'7','auxiliary_heat_age':'log(4/3)/nu, strictly inside the fine window log2/nu','heated_curl_squared_upper':str(qcap),'centered_series_ratio':str(rho),'cost_strict_lower':str(cmean/(b*b+qcap)),'initial_full_NS':original,'initial_resolved_NS':resolved,'actual_viscous_filtered_growth_sufficient':'A>'+str(K)+'nu','core_reinforcing_and_filtered_growth_sufficient':'A>'+str(max(32,K))+'nu','physical_scope':'analytic actual unforced NS local interval at one fixed auxiliary heat age; no all-age fine return sign','G2_original_history_price':'OPEN','new_Lean_proof':False},indent=2,sort_keys=True))
