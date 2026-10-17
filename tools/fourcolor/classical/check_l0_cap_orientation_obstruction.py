"""Test exact wired-cap geometry at both ends of the same original P4.

The rotation and its global mirror are both inspected. No graph, source
colouring or history is generated. A missing edge is a structural failure
of this family-supply assertion, not a counterexample to L0 selection.
"""
from pathlib import Path
import argparse,hashlib,json,sys
T=Path(__file__).resolve().parent
parser=argparse.ArgumentParser(description=__doc__)
parser.add_argument('--check',action='store_true')
args=parser.parse_args()
sys.path.insert(0,str(T))
from check_branched_constructor_repair import ordered_ports, expanded_layout, insert
from check_l0_hexagon_supplier_obstruction import native
source40=json.loads((T/'l0-hexagon-supplier-input.json').read_text())
original40=json.loads((T/source40['source_fixture']).read_text())
source58=json.loads((T/'l0-source-parity-return-input.json').read_text())
rows=[]
for name,raw,path in [('hard40',original40,source40['path'][::-1]),('control58',source58,source58['path'])]:
 original={int(v):list(ws) for v,ws in raw['smaller_rotation'].items()}
 baseports=ordered_ports(original,path)
 new,_=insert(original,path,baseports,expanded_layout(path,baseports))
 endpoint_checks=[native(original),native(new)]
 for mirror in (False,True):
  rot={v:ws[::-1] if mirror else ws[:] for v,ws in original.items()}
  R=lambda d:(d[0],rot[d[0]][(rot[d[0]].index(d[1])+1)%3])
  flip=lambda d:d[::-1]
  nxt=lambda d:flip(R(d))
  phi=lambda d:R(flip(d))
  def period5(d):
   b=d
   for _ in range(5):b=phi(b)
   return b==d
  for backwards in (False,True):
   path_now=tuple(path[::-1] if backwards else path)
   ports=ordered_ports(rot,path_now)
   if not mirror:
    assert ports==(baseports[3:]+baseports[:3] if backwards else baseports)
   target,_=insert(rot,path_now,ports,expanded_layout(path_now,ports))
   kept=set(original)-set(path)
   relabel={v:v for v in kept}
   for u,v in baseports:
    old_owner=new[v][original[v].index(u)]
    new_owner=target[v][rot[v].index(u)]
    assert old_owner not in relabel or relabel[old_owner]==new_owner
    relabel[old_owner]=new_owner
   known=set(relabel)
   known_images=set(relabel.values())
   for u in set(new)-known:
    neighbours={relabel[v] for v in new[u] if v in known}
    choices=[v for v in set(target)-set(relabel.values())
             if set(target[v])&known_images==neighbours]
    assert len(choices)==1
    relabel[u]=choices[0]
   assert len(relabel)==len(set(relabel.values()))==len(target)
   for v,ws in new.items():
    image=[relabel[w] for w in ws]
    expected=target[relabel[v]]
    if mirror:expected=expected[::-1]
    assert any(image==expected[k:]+expected[:k] for k in range(3))
   candidates=[]
   for u in rot:
    for v in rot[u]:
     r=(u,v)
     if not period5(r) or not period5(R(r)):continue
     a=flip(R(r));b=nxt(a);c=nxt(b);f=flip(R(flip(r)));g=nxt(f);h=nxt(g)
     x=R(R(flip(R(R(c)))));y=flip(R(R(x)));z=flip(R(R(y)))
     bases=[R(R(r)),a,b,c,R(R(flip(r))),f,g,h,x,y,z]
     vs=[d[0] for d in bases]
     if tuple(vs[i] for i in (3,8,9,10))!=path_now:continue
     def dart(v,s):
      d=bases[v]
      for _ in range(s):d=R(d)
      return d
     lhs=flip(dart(9,1));rhs=dart(5,2)
     exposed=all(dart(v,s)[1] not in vs for v,s in [(7,2),(6,2),(10,1),(10,2),(8,0),(2,2),(1,2)])
     candidates.append({'root':list(r),'vertices':vs,'wire':lhs==rhs,'wire_darts':[list(lhs),list(rhs)],'injective':len(set(vs))==11,'seven_exposed':exposed})
   rows.append({'source':name,'native_endpoints':endpoint_checks,'global_mirror':mirror,'path_reversed':backwards,'path':list(path_now),'larger_target_isomorphism_fixes_every_exterior_vertex':True,'target_cyclic_stars_match_up_to_global_mirror':True,'candidates':candidates,'valid_cap_geometry':any(x['wire'] and x['injective'] and x['seven_exposed'] for x in candidates)})
result={'scope':__doc__,'new_graphs':0,'new_colouring_models':0,'history_search':False,'kernel_certified':False,'rows':rows,'universal_class_selection_refuted':False,'input_sha256':{p.name:hashlib.sha256(p.read_bytes()).hexdigest() for p in [T/'l0-hexagon-supplier-input.json',T/source40['source_fixture'],T/'l0-source-parity-return-input.json']},'script_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest()}
assert not any(row['valid_cap_geometry'] for row in rows if row['source']=='hard40')
assert sum(row['valid_cap_geometry'] for row in rows if row['source']=='control58')==1
receipt=T/'l0-cap-orientation-obstruction.json'
if args.check:
 assert json.loads(receipt.read_text())==result
 print('Cap orientation replay passed: retained40 lacks the exact cap at either end, including mirrors; retained58 supplies the control. L0 selection remains open.')
else:
 receipt.write_text(json.dumps(result,indent=2)+'\n')
 print('Saved exact cap orientation and missing-edge replay.')
