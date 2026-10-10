#!/usr/bin/env python3
"""Replay an explicit joint cap-and-row colouring in the normalized fine-dart model.

A recursive shell path visits every cap vertex. Alternating its two colours
exposes two exceptional ports; an explicit row cursor carries those ports.
Both caps and every row are verified against the complete mate involution.
The direct shell formula is also checked against that path construction.
Lean proves the direct cap colouring uniformly. This finite replay does not
prove the uniform cap path, the correspondence with the Lean phaseClosed
map, or geometric supply for branched sources.
"""
from pathlib import Path
import argparse
import hashlib
import json
import time
from check_refined_belt_successor import vertices, flip, cap

if not __debug__:
    raise RuntimeError("This checker requires Python assertions.")

ROOT = Path(__file__).resolve().parents[3]
RECEIPT = Path(__file__).with_name("refined-cap-shell-path-replay.json")

def shell(r,q):
 i,j=divmod(q%(5*(2*r+1)),2*r+1);b=j//2;down=j%2
 return ('L',i,down,r-b-down,b)

def path(k,t):
 assert 0<=t<k
 if k==1:return [shell(0,i) for i in [0,4,3,2,1]]
 r=k-1;L=2*r+1;inner_t=min(t,r-1);inside=path(r,inner_t)
 if t<r:
  first=[shell(r,2*t-j) for j in range(4*L)]
  last=[shell(r,2*t+1+j) for j in range(L)]
 else:
  first=[shell(r,2*t+j) for j in range(L)]
  last=[shell(r,2*inner_t+1-j) for j in range(4*L)]
 return first+list(reversed(inside))+last

def cap_colour(k,t,z):
 order=path(k,t);assert len(order)==5*k*k and len(set(order))==len(order)
 keep={v for v in vertices(k,0) if v[0]=='L'};assert set(order)==keep
 field={(v,s):0 for v in keep for s in range(3)}
 for n,(v,u) in enumerate(zip(order,order[1:])):
  sides=[s for s in range(3) if flip(k,0,0,(v,s))[0]==u];assert len(sides)==1
  s=sides[0];d=(v,s);mate=flip(k,0,0,d)
  value=3-z if n%2==0 else z
  assert field[d]==field[mate]==0
  field[d]=field[mate]=value
 assert order[0]==cap(k,'L',t)[0] and order[-1]==cap(k,'L',k+t)[0]
 for v in (order[0],order[-1]):
  field[v,1]=3-field[v,0]-field[v,2]
 for v in keep:assert len({field[v,s] for s in range(3)})==3
 for d,z in field.items():
  mate=flip(k,0,0,d)
  if mate[0] in keep:assert field[mate]==z
 return field

def direct_cap_colour(k,t,seed):
 """The uniform Lean shell formula, in the checker's three-colour notation."""
 assert 0<=t<k and seed in (1,2)
 pairs=[(seed,3-seed)]
 for r in range(1,k):
  u,v=pairs[-1]
  pairs.append((3-v,u) if r<=t else (v,3-u))
 def cyclic(r,q):
  L=2*r+1
  if r==0:return 0 if q==0 else (3-seed if q%2==0 else seed)
  c=2*r-1 if r<=t else 2*t
  u,v=pairs[r-1]
  a=v if r<=t else 3-u
  b=3-u if r<=t else 3-v
  if q in (c,c+L):return 0
  if c<q<c+L:n,z=q-c-1,a
  elif c+L<q:n,z=q-c-L-1,b
  else:n,z=q+5*L-c-L-1,b
  return z if n%2==0 else 3-z
 def outward(r,q):
  if r==0:return seed if q==0 else (3-seed if q==1 else 0)
  L=2*r+1;c=2*r-1 if r<=t else 2*t
  u,v=pairs[r-1]
  a=v if r<=t else 3-u
  b=3-u if r<=t else 3-v
  return {c:3-b,c+1:3-a,c+L:a,c+L+1:3-b}.get(q,0)
 field={}
 keep={v for v in vertices(k,0) if v[0]=='L'}
 for v in keep:
  _,i,down,a,b=v;r=a+b+down;L=2*r+1;q=i*L+2*b+down
  left=cyclic(r,(q-1)%(5*L));right=cyclic(r,q);out=outward(r,q)
  values=(left,right,out) if down else (left,out,right)
  assert len(set(values))==3
  for s,z in enumerate(values):field[v,s]=z
 for d,z in field.items():
  mate=flip(k,0,0,d)
  if mate[0] in keep:assert field[mate]==z
 expected=[0]*(5*k);expected[t],expected[k+t]=pairs[-1]
 assert [field[cap(k,'L',c)] for c in range(5*k)]==expected
 assert field==cap_colour(k,t,pairs[-1][0])
 return field

def row(x):
 # For two equal spikes choose the fixed third internal diagonal; for two
 # different spikes exchange them through one row using one cursor change.
 w=len(x);spikes=[(i,z) for i,z in enumerate(x) if z];assert len(spikes)==2
 (a,za),(b,zb)=spikes
 if za==zb:
  a_col=[za if q==0 else 0 for q in x]
 else:
  # Valid cyclic cursor at the two exceptional ports: constant on each
  # intervening zero-colour run, changing at both isolated spikes.
  a_col=[zb if (i-a)%w < (b-a)%w else za for i in range(w)]
  a_col[a]=0;a_col[b]=0
 b_col=[3-x[(i+1)%w]-a_col[(i+1)%w] for i in range(w)]
 assert all(a_col[i]!=x[i] and a_col[i]!=b_col[i] for i in range(w))
 y=[3-a_col[i]-b_col[i] for i in range(w)]
 return a_col,b_col,y

def joint(k,h,p,t=0):
 assert h>=1
 north=cap_colour(k,t,1)
 x=[north[cap(k,'L',c+p)] for c in range(5*k)]
 ringfields=[]
 for r in range(h):
  a,b,y=row(x);ringfields.append((x,a,b,y));x=y
 # Mirror a matching southern cap with independently selected phase.
 special=[(i,z) for i,z in enumerate(x) if z]
 (c,z),(d,z1)=special
 assert (d-c)%(5*k) in (k,4*k)
 # A mirrored cap may require swapping which exceptional port is first.
 # Choose the reflected endpoint order directly; no colouring search.
 mirror_c=(5*k-1-c)%(5*k);mirror_d=(5*k-1-d)%(5*k)
 first=mirror_c if (mirror_d-mirror_c)%(5*k)==k else mirror_d
 panel,s=divmod(first,k)
 zz=x[(5*k-1-first)%(5*k)]
 south=cap_colour(k,s,zz);full={}
 assert [south[cap(k,'L',(5*k-1-u-panel*k)%(5*k))] for u in range(5*k)]==x
 for v in vertices(k,h):
  for side in range(3):
   if v[0]=='L':full[v,side]=north[v,side]
   elif v[0]=='R':
    _,i,down,a,b=v
    full[v,side]=south[(('L',(-i-1-panel)%5,down,a,b),side)]
   elif v[0]=='A':
    _,r,c=v;x,a,b,y=ringfields[r];full[v,side]=(b[(c-1)%(5*k)],a[c],x[c])[side]
   else:
    _,r,c=v;x,a,b,y=ringfields[r];full[v,side]=(b[c],a[c],y[c])[side]
 for v in vertices(k,h):assert len({full[v,s] for s in range(3)})==3
 for d,z in full.items():assert full[flip(k,h,p,d)]==z,(k,h,p,d)
 return len(full)//3

def replay():
 records=[]
 for k in range(1,17):
  for t in range(k):
   cap_colour(k,t,1)
   for seed in (1,2):direct_cap_colour(k,t,seed)
  for h in sorted({1,2,k}):
   for p in sorted({0,1,k//2,k,5*k-1}):
    records.append(dict(frequency=k,height=h,phase=p,vertices=joint(k,h,p)))
 paths=[
  "tools/fourcolor/classical/check_refined_cap_shell_path.py",
  "tools/fourcolor/classical/check_refined_belt_successor.py",
  "tools/fourcolor/classical/check_refined_belt_geometry.py",
  "lean/mettapedia/Mettapedia/GraphTheory/FourColor/RefinedCapShellGeometry.lean",
  "lean/mettapedia/Mettapedia/GraphTheory/FourColor/RefinedCapLayerColouring.lean",
  "lean/mettapedia/Mettapedia/GraphTheory/FourColor/RefinedCapColouring.lean",
  "lean/mettapedia/Mettapedia/GraphTheory/FourColor/TwoExceptionalPortRow.lean"]
 return dict(scope="Exact finite normalized model; direct cap colouring proved uniformly in Lean; uniform path and phaseClosed correspondence remain open",
  frequency_range=[1,16],height_selection="distinct elements of {1,2,k}",
  phase_selection="distinct elements of {0,1,k//2,k,5*k-1}",
  cap_paths_checked=sum(range(1,17)),cases=len(records),
  direct_cap_colourings_checked=2*sum(range(1,17)),
  vertices_checked=sum(r["vertices"] for r in records),
  case_digest=hashlib.sha256(json.dumps(records,sort_keys=True).encode()).hexdigest(),
  source_sha256={p:hashlib.sha256((ROOT/p).read_bytes()).hexdigest() for p in paths},
  catalogue_entries_removed=0,new_colour_table_bytes=0)

if __name__=="__main__":
 parser=argparse.ArgumentParser()
 parser.add_argument("--check",action="store_true")
 args=parser.parse_args();started=time.monotonic();result=replay()
 if args.check:
  assert json.loads(RECEIPT.read_text())==result,"Replay receipt is stale"
 else:
  RECEIPT.write_text(json.dumps(result,indent=2)+"\n")
 print(json.dumps(dict(cases=result["cases"],vertices_checked=result["vertices_checked"],
  seconds=round(time.monotonic()-started,3),checked=args.check)))
