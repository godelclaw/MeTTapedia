#!/usr/bin/env python3
"""Exact rooted-chart calibration for the complete four-dimensional Maxwell block.

SymPy solves one periodic profile. Independent Fraction arithmetic checks
all full-cell stationarity stencils, tree-gauge zeros and the exact physical,
mean-kernel and coordinate bounds. Three transverse profiles superpose in
the full four-dimensional quadratic law. This is an exact external
calculation; no nonlinear SU(2) conclusion is inferred.
"""
from pathlib import Path
from datetime import datetime,timezone
from fractions import Fraction as F
import sympy as s,itertools,json,hashlib
b=Path(__file__).parent;L=12
f=list(map(s.Rational,[0,1]))+[s.Rational(7,4),s.Rational(2),s.Rational(7,4),s.Rational(1),s.Rational(0),s.Rational(-1),s.Rational(-7,4),s.Rational(-2),s.Rational(-7,4),s.Rational(-1)]
Lap=s.zeros(2*L);Q=s.zeros(L,2*L)
for i in range(2*L):Lap[i,i]+=2;Lap[i,(i-1)%(2*L)]-=1;Lap[i,(i+1)%(2*L)]-=1
for i in range(L):Q[i,2*i]=Q[i,2*i+1]=1
g=(Lap+Q.T*Q/2).inv()*(Q.T*s.Matrix(f)/2)
e=Q*g-s.Matrix(f)
assert Lap*g+Q.T*e/2==s.zeros(2*L,1)
assert max(abs(f[(i+1)%L]-f[i]) for i in range(L))==1
fine=max(abs(g[(i+1)%(2*L)]-g[i]) for i in range(2*L));kernel=3*max(abs(x) for x in e)
roots=[(abs(g[2*i]+g[2*i+delta]-f[i]),i,delta,g[2*i]+g[2*i+delta]-f[i]) for i in range(L) for delta in [0,1]]
root=max(roots);maximum=3*root[0]
assert fine<s.Rational(1,2) and kernel<s.Rational(1,2) and maximum>s.Rational(1,2)
# Check complete four-dimensional rooted stationarity on the period-L cell quotient for each transverse source.
bits=list(itertools.product([0,1],repeat=4));tree=set()
for eps in bits[1:]:
 mu=max(i for i in range(4) if eps[i]);origin=list(eps);origin[mu]-=1;tree.add((tuple(origin),mu))
checks=[]
for nu in [1,2,3]:
 A={}
 for x,eps,mu in itertools.product(range(L),bits,range(4)):
  if mu==0:z=g[2*x+eps[nu]]+(2*eps[0]-1)*g[2*x]
  elif mu==nu and eps[nu]:z=(s.Rational(1,2)-eps[0])*(g[(2*x+2)%(2*L)]-g[2*x])
  else:z=s.Rational(0)
  A[x,eps,mu]=F(int(s.numer(z)),int(s.denom(z)))
 def shift(x,eps,mu):
  zz=list(eps);zz[mu]=1-zz[mu];return ((x+(eps[mu] if mu==nu else 0))%L,tuple(zz))
 grad={k:F(0) for k in A};checked_fine=F(0);checked_root=F(0);checked_kernel=F(0)
 for x,eps in itertools.product(range(L),bits):
  for mu,kappa in itertools.combinations(range(4),2):
   xm,em=shift(x,eps,mu);xn,en=shift(x,eps,kappa)
   row=[((x,eps,mu),1),((xm,em,kappa),1),((xn,en,mu),-1),((x,eps,kappa),-1)]
   v=sum(a*A[k] for k,a in row);checked_fine=max(checked_fine,abs(v))
   for k,a in row:grad[k]+=a*v
 for x,mu in itertools.product(range(L),range(4)):
  row=[]
  for eps in bits:
   xn,en=shift(x,eps,mu);row.extend([((x,eps,mu),F(1,16)),((xn,en,mu),F(1,16))])
  v=sum(a*A[k] for k,a in row)-(F(int(s.numer(f[x])),int(s.denom(f[x]))) if mu==0 else 0)
  checked_kernel=max(checked_kernel,abs(v))
  for k,a in row:grad[k]+=4*a*v
 for (x,eps,mu),value in A.items():
  reference=F(int(s.numer(f[x])),int(s.denom(f[x]))) if mu==0 and eps[0] else F(0)
  checked_root=max(checked_root,abs(value-reference))
 assert checked_fine==F(int(s.numer(fine)),int(s.denom(fine)))
 assert checked_kernel==F(int(s.numer(kernel/3)),int(s.denom(kernel/3)))
 assert checked_root==F(int(s.numer(root[0])),int(s.denom(root[0])))
 assert all(grad[k]==0 for k in grad)
 assert all(A[x,eps,mu]==0 for x in range(L) for eps,mu in tree)
 checks.append({'transverse_direction':nu,'exact_stationarity_equations':len(grad),'residual':'0','tree_links':'0','checked_fine_curvature':str(checked_fine),'checked_mean_kernel_mismatch':str(checked_kernel),'checked_root_displacement':str(checked_root)})
r={'utc':datetime.now(timezone.utc).isoformat(),'script_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),'scope':'EXTERNAL exact rational certificate for an explicit single-color four-dimensional Maxwell alpha4 conditional, coarse side12 fine side24. Full16parities, all64links (including15rooted tree zeros), three transverse components. Linearity gives their superposition. The scalar certificate is external to Lean and does not estimate the nonlinear SU2 Haar law.','status':'EXACT_RATIONAL_PASS','coarse_profile':[str(x) for x in f],'fine_profile':[str(x) for x in g],'coarse_curvature_max':'1','fine_curvature_max':str(fine),'root_noise_max':str(maximum),'root_witness_per_axis':{'coarse_coordinate':root[1],'fine_parity':root[2],'signed_component':str(root[3])},'mean_kernel_mismatch_max':str(kernel),'decimal_values':{'fine_curvature':float(fine),'root_noise':float(maximum),'kernel_mismatch':float(kernel)},'exact_full_cell_checks':checks}
(b/'averaged_root_chart_results.json').write_text(json.dumps(r,indent=2)+'\n');print(json.dumps({k:r[k] for k in ['status','coarse_curvature_max','fine_curvature_max','root_noise_max','mean_kernel_mismatch_max','decimal_values','exact_full_cell_checks']},indent=2))
