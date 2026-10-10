#!/usr/bin/env python3
"""Check literal fine-dart deletion against the proposed cap/height/phase model.

This finite geometric check does not prove the correspondence with the Lean
wireShortened map, branched preservation or native terminal colourability.
"""
from pathlib import Path
import argparse
import hashlib
import sys
import json
from collections import Counter
import check_refined_belt_geometry as cells
from check_branched_constructor_repair import class_check

if not __debug__:
    raise RuntimeError("This checker requires Python assertions.")

ROOT = Path(__file__).resolve().parents[3]
RECEIPT = Path(__file__).with_name("refined-belt-successor-replay.json")
RULES = cells.side_rules()


def cap(k,side,c):
 i,t=divmod(c%(5*k),k)
 if side=='R':t=k-1-t
 return (side,i,0,k-1-t,t),1


def flip(k,h,phase,d):
 v,s=d
 if v[0] in ('L','R'):
  side,i,down,a,b=v
  if not down and s==1 and a+b+1==k:
   c=i*k+(b if side=='L' else k-1-b)
   if h==0:return cap(k,'R',(c-phase)%(5*k)) if side=='L' else cap(k,'L',(c+phase)%(5*k))
   return (('A',0,(c-phase)%(5*k)),2) if side=='L' else (('B',h-1,c),2)
  layer=0 if side=='L' else 3
  j,t,dd,aa,bb,ss=cells.fine_flip(k,(i,layer,down,a,b,s),RULES)
  assert t==layer
  return ((side,j,dd,aa,bb),ss)
 tag,r,c=v
 if tag=='A':
  if s==0:return (('B',r,(c-1)%(5*k)),0)
  if s==1:return (('B',r,c),1)
  return (('B',r-1,c),2) if r else cap(k,'L',c+phase)
 if s==0:return (('A',r,(c+1)%(5*k)),0)
 if s==1:return (('A',r,c),1)
 return (('A',r+1,c),2) if r+1<h else cap(k,'R',c)


def vertices(k,h):
 for side in ('L','R'):
  for i in range(5):
   for down in range(2):
    for a in range(k):
     for b in range(k-a-down):yield (side,i,down,a,b)
 for r in range(h):
  for c in range(5*k):
   for tag in ('A','B'):yield (tag,r,c)


def geometry(k,h,p):
 vs=list(vertices(k,h));index={v:i for i,v in enumerate(vs)}
 for v in vs:
  for s in range(3):assert flip(k,h,p,flip(k,h,p,(v,s)))==(v,s)
 rot={index[v]:[index[flip(k,h,p,(v,s))[0]] for s in range(3)] for v in vs}
 _,faces,_=class_check(rot)
 return Counter(map(len,faces))


def test_deletion(k,h,p):
 assert h>=2
 deleted={('A',r,c) for r in (0,1) for c in range(5*k)}|{('B',r,c) for r in (0,1) for c in range(5*k)}
 def back(v):return v if v[0] in ('L','R') else (v[0],v[1]+2,v[2])
 def redirect(d):
  v,s=d;old=flip(k,h,p,d)
  if old[0] not in deleted:return old
  if v[0]=='L':
   _,a,b,c,e=v
   assert s==1 and not b and c+e+1==k
   col=a*k+e-p-1
   return (('A',2,col%(5*k)),2) if h>2 else cap(k,'R',col)
  if v[0]=='R':
   _,a,b,c,e=v
   assert h==2 and s==1 and not b and c+e+1==k
   return cap(k,'L',a*k+k-1-e+p+1)
  assert v[0]=='A' and v[1]==2 and s==2
  return cap(k,'L',v[2]+p+1)
 for v in vertices(k,h-2):
  for s in range(3):
   e=flip(k,h-2,p+1,(v,s))
   assert redirect((back(v),s))==(back(e[0]),e[1]),(k,h,p,v,s)
 return dict(k=k,height=h,phase=p,successor_height=h-2,successor_phase=(p+1)%(5*k),target_faces={str(length):count for length,count in sorted(geometry(k,h-2,p+1).items())},retained_darts_checked=3*len(list(vertices(k,h-2))),removed_vertices=len(deleted))

def replay():
    records = []
    for k in range(2, 11):
        geometry(k, k, 0)
        h, p = k, 0
        while h >= 2:
            records.append(test_deletion(k, h, p))
            h -= 2
            p += 1
    paths = {
        "tools/fourcolor/classical/check_refined_belt_successor.py",
        "lean/mettapedia/Mettapedia/GraphTheory/FourColor/RefinedIcosahedralBelt.lean",
    }
    for module in tuple(sys.modules.values()):
        filename = getattr(module, "__file__", None)
        if filename:
            path = Path(filename).resolve()
            if path.is_relative_to(ROOT / "tools/fourcolor") and path.suffix == ".py":
                paths.add(str(path.relative_to(ROOT)))
    return {
        "scope": "Exact finite fine-dart deletion and successor model; no Lean surgery bridge or native recursive base.",
        "candidate_update": "(cap refinement k, belt height h, attachment phase p) -> (k,h-2,p+1)",
        "source_pins": {p: hashlib.sha256((ROOT / p).read_bytes()).hexdigest() for p in sorted(paths)},
        "records": records,
        "catalogue_entries_removed": 0,
    }


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args()
    result = replay()
    if args.check:
        assert json.loads(RECEIPT.read_text()) == result, "The saved successor receipt differs."
    else:
        RECEIPT.write_text(json.dumps(result, indent=2) + "\n")
    print(json.dumps({"successor_checks": len(result["records"]),
        "retained_darts_checked": sum(r["retained_darts_checked"] for r in result["records"]),
        "frequencies": [2, 10]}))
