#!/usr/bin/env python3
"""Generate exact native boundary-triangle consumers, without colouring data.

Input records describe full embedded vertex maps and transported selected
edges. Every generated map, contraction, ordered ring and repair is checked
again in Lean; the generator is outside the proof's trusted base.

The reference mathematics is due to Robertson, Sanders, Seymour and Thomas,
Gonthier and Werner, and Chris Emery. Native construction decoding follows
the pinned MIT-licensed port, whose licence is retained in the Lean package.
"""
from argparse import ArgumentParser
from hashlib import sha256
from pathlib import Path
import json
import re

import configuration_map_isomorphism as c

if not __debug__:
    raise SystemExit('Run without optimization: assertions validate the generator.')


def main():
 parser=ArgumentParser(description=__doc__)
 parser.add_argument('--reference',type=Path,required=True)
 parser.add_argument('--configurations',type=Path,required=True)
 parser.add_argument('--spec',type=Path,required=True)
 parser.add_argument('--prefix',required=True)
 parser.add_argument('--output',type=Path,required=True)
 parser.add_argument('--report',type=Path,required=True)
 args=parser.parse_args()
 assert args.prefix.isidentifier()
 ref=args.reference.resolve();out=args.output.resolve();out.mkdir(parents=True,exist_ok=True)
 source=args.configurations.read_bytes()
 assert sha256(source).hexdigest()==c.EXPECTED_HASHES['configurations']
 assert sha256((ref/'FourColor/Configurations.lean').read_bytes()).hexdigest()==c.EXPECTED_HASHES['lean_programs']
 rows=c.records(source.decode())
 programs=c.inventory.read_lean_programs((ref/'FourColor/Configurations.lean').read_text())
 spec=json.loads(args.spec.read_text())
 hits=next(b['steps'] for b in spec['batches'] if b['prefix']==args.prefix) if isinstance(spec,dict) else spec
 parents={h['lower']:h['upper'] for h in hits}
 contracts={}
 for h in hits:
  for n,es in [(h['lower'],h['child_contract']),(h['upper'],h['parent_contract'])]:
   es={frozenset((a-1,b-1)) for a,b in es}
   if n in contracts:assert contracts[n]==es
   contracts[n]=es
 def literal(value):
  return '"'+''.join(r'\u0008' if c == chr(8) else r'\u000c' if c == chr(12) else json.dumps(c)[1:-1] for c in value)+'"'
 def string(xs,base=0):
  assert all(0 <= base+x < 128 for x in xs), 'Table entries must be single UTF-8 bytes'
  value=''.join(chr(base+x) for x in xs)
  encoded=literal(value)
  assert json.loads(encoded).encode('utf8') == bytes(base+x for x in xs)
  return encoded
 nums=lambda xs:'['+', '.join(map(str,xs))+']'
 def prog_lines(prog):
  xs=['.rotate '+str(x[1]) if x[0]=='R' else '.join' if x[0]=='H' else '.fork' for x in prog]
  return '[\n  '+',\n  '.join(', '.join(xs[i:i+6]) for i in range(0,len(xs),6))+']'
 def render_input(name,n,v,maxdeg,contract_indices,program,edge,node,face,vertex,reps,ring,boundary,selected):
  return f'''
def selected{name} : Config := {{ cf{name} with contract := {nums(contract_indices)} }}
def program{name} : List Step := {prog_lines(program)}
theorem reference{name} : evaluate program{name} = cfmap selected{name} := evaluate_eq _
def table{name} : Data {n} where
  base := 0
  edges := {string(edge)}
  nodes := {string(node)}
  faces := {string(face)}
  cancel := by decide +kernel
set_option maxHeartbeats 4000000 in
-- Decode the complete nested construction into one finite permutation table.
theorem numbered{name} : numbered program{name} = table{name}.map := by
  apply table{name}.eq_of_tables
  decide +kernel
def vertex{name} : Fin {n} → Fin {v} := lookup {string(vertex,65)}
def representative{name} : Fin {v} → Fin {n} := lookupBase 0 {string(reps)}
def graph{name} : SimpleGraph (Fin {v}) :=
  ConfigurationFaceGraph.graph table{name}.map vertex{name}
    (by decide +kernel) (by decide +kernel)
instance : DecidableRel graph{name}.Adj := by unfold graph{name}; infer_instance
def faces{name} : ConfigurationFaceGraph.Presentation table{name}.map graph{name} where
  vertex := vertex{name}
  representative := representative{name}
  vertex_rep := by decide +kernel
  vertex_face := by decide +kernel
  same_face := ConfigurationFaceGraph.same_face_of_reaches (n := {maxdeg}) (by decide +kernel)
  adjacent := fun _ _ => Iff.rfl
def realization{name} : Realization (cfmap selected{name}) table{name} 0 :=
  reference{name} ▸
    ({{
      numbering := (index program{name}).symm
      map_eq := numbered{name}
      point_eq := by decide +kernel }} : Realization (evaluate program{name}) table{name} 0)
def ring{name} : List (Fin {n}) := {nums(ring)}
def boundary{name} : List (Fin {v}) := {nums(boundary)}
theorem cpring{name} : table{name}.map.cpring 0 = ring{name} := by
  apply Hypermap.cpring_eq
  · unfold IsCyclicChain; decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
theorem ringTrace{name} (et : List Color) :
    (cfmap selected{name}).map.RingTrace (cfring selected{name}).reverse et ↔
      KempeBoundarySplit.GraphTrace graph{name} boundary{name}.reverse et := by
  rw [cfring, List.reverse_reverse, realization{name}.forwardRingTrace,
    cpring{name}, faces{name}.ringTrace_iff]
  rfl
def darts{name} : List (Fin {n}) := {nums(selected)}
set_option maxHeartbeats 4000000 in
-- Transport the native kernel-edge enumeration through the construction.
theorem enumeration{name} : (ctrenum selected{name}.prog).map realization{name}.numbering =
    numberedKernelEdges program{name} :=
  Realization.map_numbering_of_heq (n := {n}) (t := table{name}) (p := 0)
    {{
      numbering := (index program{name}).symm
      map_eq := numbered{name}
      point_eq := by decide +kernel }} reference{name} (kernelEdges_heq program{name})
set_option maxHeartbeats 4000000 in
-- Decode the chosen interior edge, without a colouring certificate.
theorem contract{name} : (cfcontract selected{name}).map realization{name}.numbering =
    darts{name} := by
  unfold cfcontract
  erw [← listMask_map, enumeration{name}]
  decide +kernel
theorem contractTrace{name} (et : List Color) :
    (cfmap selected{name}).map.CcRingTrace (cfcontract selected{name})
      (cfring selected{name}).reverse et ↔
      ∃ k : faces{name}.ContractAssignment darts{name},
        et = trace (boundary{name}.reverse.map k.val) := by
  rw [realization{name}.ccRingTrace, contract{name}, cfring, List.reverse_reverse,
    realization{name}.ring, cpring{name}, faces{name}.ccRingTrace_iff]
  rfl
set_option maxHeartbeats 2000000 in
-- Reduce the geometric contract decoder, without any repair ranks.
/-- Validate only the selected contraction's geometry. -/
theorem valid{name} : (cfmap selected{name}).map.ValidContract
    (cfring selected{name}) (cfcontract selected{name}) := by
  have hs : (contractCtree selected{name}).isSome = true := by decide +kernel
  cases hc : contractCtree selected{name} with
  | none => simp [hc] at hs
  | some ct => exact (contract_ctreeP hc).1
'''
 inputs=['''import MettapediaFourColor.ConfigurationContract
import MettapediaFourColor.ExecutableContract
import MettapediaFourColor.BoundaryTriangleContractRepair
import FourColor.Configurations

/-!
# Native geometry for boundary-triangle repair extensions

Complete permutation tables, ring orders and selected edges are checked
against the reference constructors. The tables contain geometry only.
Alternative lower contracts retain all selected parent edges.

The reference mathematics is due to Robertson, Sanders, Seymour and
Thomas, Gonthier and Werner, and Chris Emery.
-/

namespace FourColor.BoundaryTriangleExtensionInputs

open ExecutableConfiguration ConfigurationTable
set_option maxRecDepth 32768
''']
 data={}
 for slot in sorted(contracts):
  row=rows[slot-1];name=f'{slot:03}';raw=c.decode(programs[slot-1][2])
  native=c.isomorphism(row,raw,[raw['contract_darts'][i] for i in programs[slot-1][1]] if slot not in parents else None)
  assert native
  face_to_g={f:i for i,f in enumerate(native['vertex_to_decoded_face'])}
  n=len(raw['edge']);order=[d for k in range(n-2,-1,-2) for d in [k,k+1]];inv={d:i for i,d in enumerate(order)}
  edge=[inv[raw['edge'][i]] for i in order];face=[inv[raw['rotation'][i]] for i in order]
  node=c.inverse([face[edge[i]] for i in range(n)])
  vertex=[face_to_g[raw['face_ids'][i]] for i in order];v=row['vertices'];reps=[vertex.index(i) for i in range(v)]
  rawnode=c.inverse([raw['rotation'][raw['edge'][i]] for i in range(n)])
  ring=[inv[d] for d in c.cycle(c.inverse(rawnode),rawnode[raw['point']])]
  boundary=[vertex[d] for d in ring][::-1];wanted=contracts[slot]
  contract_indices=[i for i,d in enumerate(raw['contract_darts']) if frozenset((face_to_g[raw['face_ids'][d]],face_to_g[raw['face_ids'][raw['edge'][d]]])) in wanted]
  assert len(contract_indices)==len(wanted)
  if slot not in parents:assert set(contract_indices)==set(programs[slot-1][1])
  selected=[inv[raw['contract_darts'][i]] for i in contract_indices]
  maxdeg=max(sum(u==i for u,_ in row['darts']) for i in range(1,v+1))
  block=render_input(name,n,v,maxdeg,contract_indices,programs[slot-1][2],edge,node,face,vertex,reps,ring,boundary,selected)
  inputs.append(block)
  data[slot]=dict(vertices=v,darts=n,vertex=vertex,edge=edge,node=node,ring=ring,boundary=boundary,marked=[sorted(e) for e in wanted],indices=contract_indices)
 inputs.append('\nend FourColor.BoundaryTriangleExtensionInputs\n')
 # Keep finite tables flat; split only string literals, not their semantics.
 def wrap(s):
  lines=[]
  for line in s.splitlines():
   if len(line)>100 and '"' in line and not line.startswith('--'):
    start=line.index('"');value=json.loads(line[start:]);prefix=line[:start]
    chunks=[];piece=''
    for ch in value:
     limit=94-len(prefix) if not chunks else 86
     if piece and len(literal(piece+ch))>limit:chunks.append(piece);piece=''
     piece+=ch
    if piece:chunks.append(piece)
    assert ''.join(json.loads(literal(z)) for z in chunks)==value
    paren=('lookup ' in prefix or 'lookupBase ' in prefix)
    lines.append(prefix+('(' if paren else '')+literal(chunks[0])+(' ++' if len(chunks)>1 else (')' if paren else '')))
    lines.extend('    '+literal(z)+(' ++' if k<len(chunks)-1 else (')' if paren else '')) for k,z in enumerate(chunks[1:],1))
   else:lines.append(line)
  return '\n'.join(lines)+'\n'
 (out/(args.prefix+'Inputs.lean')).write_text(wrap('\n'.join(inputs)).replace('BoundaryTriangleExtension',args.prefix))
 refs={int(i)+1:f'Bulk.{k}{i}.reducible' for k,i in re.findall(r'Bulk\.(Cfg|Hyb)([0-9]{3})\.reducible',(ref/'FourColor/Reduce/All.lean').read_text())}
 imports=['import MettapediaFourColor.BoundaryTriangleExtensionInputs','import MettapediaFourColor.ConfigurationContractRepair','import MettapediaFourColor.KempeBoundaryReflection']
 for slot in sorted(set(parents.values())-set(parents)):
  stem=refs[slot].split('.')[1]
  if not (ref/f'FourColor/Bulk/Cfg/{stem}.lean').is_file():
   pat=re.compile('namespace .*'+stem+r'\b')
   found=[p.stem for p in (ref/'FourColor/Bulk/Cfg').glob('Grp*.lean') if pat.search(p.read_text())]
   assert len(found)==1;stem=found[0]
  imp='import FourColor.Bulk.Cfg.'+stem
  if imp not in imports:imports.append(imp)
 p=['\n'.join(imports)+'''

/-!
# Composable repairs by deleting an unselected boundary triangle

Each lower configuration inherits a retained upper repair through the
same boundary-triangle theorem. Complete contracted assignments and the
joint relation of one common exterior survive the transport. No independent
lower colouring certificate is used.
-/

namespace FourColor.BoundaryTriangleExtensionRepair

open Color BoundaryTriangleExtensionInputs BoundaryTriangleContractRepair
open Mettapedia.GraphTheory.FourColor.BoundaryTriangleSubdivision
set_option maxRecDepth 32768
''']
 for slot,d in data.items():
  name=f'{slot:03}';v=d['vertices'];nd=d['darts'];terms=' ∨\n  '.join(f'(x = {a} ∧ y = {b}) ∨ (x = {b} ∧ y = {a})' for a,b in sorted(d['marked']))
  p.append(f'''
def marked{name} (x y : Fin {v}) : Prop :=
  {terms}
instance (x y) : Decidable (marked{name} x y) := by unfold marked{name}; infer_instance

theorem marks{name} : ∀ d : Fin {nd},
    marked{name} (vertex{name} d) (vertex{name} (table{name}.map.edge d)) ↔
      d ∈ table{name}.map.insertE darts{name} := by decide +kernel

theorem source{name} (et : List Color) :
    (cfmap selected{name}).map.CcRingTrace (cfcontract selected{name})
      (cfring selected{name}).reverse et ↔
      ContractTrace graph{name} marked{name} boundary{name}.reverse et := by
  rw [contractTrace{name}]
  constructor
  · rintro ⟨k,hk⟩
    exact ⟨(ConfigurationContractRepair.assignmentEquiv faces{name} marked{name} darts{name}
      marks{name}).symm k,hk⟩
  · rintro ⟨k,hk⟩
    exact ⟨ConfigurationContractRepair.assignmentEquiv faces{name} marked{name} darts{name}
      marks{name} k,hk⟩
''')
 p.append('''
local instance {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (a b c : V) : DecidableRel (subdivide G a b c).Adj := fun x y => by
  cases x <;> cases y <;> dsimp [subdivide, removed] <;> infer_instance
''')
 steps=[]
 for h in hits:
  lo,hi=h['lower'],h['upper'];low,high=f'{lo:03}',f'{hi:03}';label=f'{low}_{high}'
  dl,dh=data[lo],data[hi];nv=dl['vertices'];nd=dl['darts'];z=h['deleted_ring_vertex']-1
  vertexmap={int(k)-1:v-1 for k,v in h['vertex_map'].items()};oldmap=[next(k for k,v in vertexmap.items() if v==i) for i in range(nv)]
  invmap=[vertexmap.get(i,0) for i in range(nv+1)]
  a,b,c0=[vertexmap[v-1] for v in h['triangle']]
  ports=dl['boundary'][::-1]
  for shift,a1 in enumerate(ports):
   b1=ports[(shift+1)%len(ports)]
   if {a1,b1}=={a,b}:a,b=a1,b1;break
  else:raise AssertionError('missing boundary edge')
  ports=ports[shift:]+ports[:shift];mapped=[oldmap[a],z]+[oldmap[v] for v in ports[1:]];want=dh['boundary'][::-1]
  shifts=[i for i in range(len(mapped)) if mapped[i:]+mapped[:i]==want];reverse=False
  if not shifts:
   reverse=True;mapped=mapped[::-1];shifts=[i for i in range(len(mapped)) if mapped[i:]+mapped[:i]==want]
  assert len(shifts)==1;upper_shift=shifts[0]
  native=[]
  for d in dl['ring']:
   if {dl['vertex'][d],dl['vertex'][dl['edge'][d]]}=={a,b}:
    tri=c.cycle(dl['node'],dl['edge'][d]);vs=[dl['vertex'][e] for e in tri]
    assert len(tri)==3 and set(vs)=={a,b,c0};native.append((d,dl['edge'][d],tri,vs))
  assert len(native)==1;x,ed,tri,vs=native[0]
  assert {frozenset(oldmap[v] for v in e) for e in dl['marked']}=={frozenset(e) for e in dh['marked']}
  rev='.reverse' if reverse else '';transport='KempeBoundaryReflection.transport_reverse' if reverse else 'transport'
  p.append(f'''
def vertices{label} : Option (Fin {nv}) ≃ Fin {nv+1} where
  toFun
    | none => {z}
    | some i => ConfigurationTable.lookup {string(oldmap,65)} i
  invFun i := if i = {z} then none else
    some (ConfigurationTable.lookup {string(invmap,65)} i)
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def insertion{label} : (subdivide graph{low} {a} {b} {c0}) ≃g graph{high} where
  toEquiv := vertices{label}
  map_rel_iff' := by decide +kernel

theorem triangle{label} :
    ({x} : Fin {nd}) ∈ ring{low} ∧ table{low}.map.edge {x} = {ed} ∧
      IsCyclicChain (fun x y => y = table{low}.map.node x) {nums(tri)} ∧
      {nums(tri)}.map vertex{low} = {nums(vs)} := by
  unfold IsCyclicChain
  decide +kernel

theorem marks{label} : ∀ x y : Option (Fin {nv}),
    lifted marked{low} x y ↔ marked{high} (insertion{label} x) (insertion{label} y) := by
  decide +kernel

def tail{label} : List (Fin {nv}) := {nums(ports[2:])}

theorem lower{label} : boundary{low}.reverse.rotate {shift} =
    {a} :: {b} :: tail{label} := by decide +kernel

theorem upper{label} :
    ((BoundaryTriangleRepair.ports ({a} : Fin {nv}) {b} tail{label}).map
      insertion{label}){rev}.rotate {upper_shift} = boundary{high}.reverse := by decide +kernel

/-- The same complete selected-edge assignment supplies this descent. -/
theorem descend{label}
    (repair : RepairsContract graph{high} marked{high} boundary{high}.reverse) :
    RepairsContract graph{low} marked{low} boundary{low}.reverse := by
  apply rotate_back _ _ _ {shift}
  rw [lower{label}]
  apply descent graph{low} marked{low} {a} {b} {c0} tail{label}
    (by decide +kernel) (by decide +kernel)
  exact {transport} insertion{label}
    (lifted marked{low}) marked{high} marks{label}
    _ _ {upper_shift} upper{label} repair
''')
  steps.append(dict(lower=lo,upper=hi,triangle=[a,b,c0],oldmap=oldmap,fresh=z,reverse=reverse,lower_shift=shift,upper_shift=upper_shift))
 for slot in sorted(set(parents.values())-set(parents)):
  name=f'{slot:03}'
  p.append(f'''
theorem base{name} : CfReducible selected{name} := by
  change CfReducible cf{name}
  exact {refs[slot]} {slot-1} (by decide) (by decide)

theorem repair{name} : RepairsContract graph{name} marked{name} boundary{name}.reverse := by
  intro et ht outside closed start
  obtain ⟨es,hs,ho⟩ := base{name}.coclosure et ((source{name} et).mpr ht) outside closed start
  exact ⟨es,(ringTrace{name} es).mp hs,ho⟩
''')
 order=[]
 def visit(n):
  if n not in parents or n in order:return
  visit(parents[n]);order.append(n)
 for n in parents:visit(n)
 for lo in order:
  low,high=f'{lo:03}',f'{parents[lo]:03}'
  p.append(f'''
theorem repair{low} : RepairsContract graph{low} marked{low} boundary{low}.reverse :=
  descend{low}_{high} repair{high}

theorem reducible{low} : CfReducible selected{low} := by
  refine ⟨valid{low},fun et ht => ?_⟩
  intro outside closed start
  obtain ⟨es,hs,ho⟩ := repair{low} et ((source{low} et).mp ht) outside closed start
  exact ⟨es,(ringTrace{low} es).mpr hs,ho⟩
''')
 p.append('\nend FourColor.BoundaryTriangleExtensionRepair\n')
 (out/(args.prefix+'Repair.lean')).write_text('\n'.join(p).replace('BoundaryTriangleExtension',args.prefix))
 args.report.write_text(json.dumps(dict(configurations=data,steps=steps,refs={n:refs[n] for n in contracts},source_sha256=sha256(source).hexdigest()),indent=2)+'\n')
 print(json.dumps(dict(module_prefix=args.prefix,configurations=len(data),steps=len(steps),retained_bases=sorted(set(parents.values())-set(parents)))))


if __name__ == "__main__":
    main()
