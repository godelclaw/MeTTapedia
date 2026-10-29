#!/usr/bin/env python3
"""Generate only finite geometric covers of the uniform auxiliary middle.

No colourings, repair ranks or closure tables are generated. Every adjacency,
overlap, ordered boundary and prescribed degree is checked again in Lean.
"""
import argparse
from pathlib import Path

from bounded_fan_geometry import geometry


def option(value, count):
    for _ in range(count):
        value = f'some ({value})'
    return value


def vector(values):
    return '![\n  ' + ',\n  '.join(map(str, values)) + ']'


def constructor(m):
    edges = {tuple(sorted((i, (i + 1) % m))) for i in range(m)}
    edges.add((0, m))
    frontier = [m] + list(range(m)) + [0]
    for fresh in range(m + 1, 2 * m):
        assert len(frontier) >= 4
        assert all(tuple(sorted((a, b))) in edges for a, b in zip(frontier[:3], frontier[1:4]))
        edges.update(tuple(sorted((fresh, v))) for v in frontier[:4])
        frontier = [frontier[0], fresh] + frontier[3:]
    assert frontier == [m, 2 * m - 1, 0]
    edges.update(tuple(sorted((2 * m, v))) for v in frontier)
    return edges


def section(d):
    m = d - 4
    r = m - 3
    g = geometry(d, 1)
    n = len(g['adjacency'])
    far = d - 2
    cap = [0, 1, 2, far + 1, far + 2, far + 3, g['hub'],
           g['petals'][-2], g['petals'][-1]]
    cap_index = {v: i for i, v in enumerate(cap)}
    cap_index[far] = 2
    middle_index = {2: 0, far: 0, g['hub']: m}
    middle_index.update({v: i + 1 for i, v in enumerate(range(3, far))})
    middle_index.update({v: m + 1 + i for i, v in enumerate(g['petals'][:-2])})
    middle_index[g['petals'][-2]] = 2 * m
    assert set(cap_index) | set(middle_index) == set(range(n))
    observed = {tuple(sorted((middle_index[a], middle_index[b])))
                for a in middle_index for b in g['adjacency'][a]
                if b in middle_index and middle_index[a] != middle_index[b]}
    assert observed == constructor(m)
    vertices = [option(str(i), m + 1) for i in range(m)]
    vertices += [option('none', m)]
    vertices += [option('none', m - 1 - i) for i in range(m - 1)]
    vertices += ['none']
    rows = vector(['[' + ','.join(map(str, sorted(g['adjacency'][i]))) + ']'
                   for i in range(n)])
    cp = vector([f'some {cap_index[v]}' if v in cap_index else 'none' for v in range(n)])
    ax = vector([f'some (vertex {middle_index[v]})' if v in middle_index else 'none'
                 for v in range(n)])
    middle_boundary = vector(range(2, far))
    return f'''
namespace Degree{d}

def rows : Fin {n} → List (Fin {n}) :=
  {rows}
def graph : SimpleGraph (Fin {n}) where
  Adj i j := j ∈ rows i
  symm := ⟨by decide +kernel⟩
  loopless := ⟨by decide +kernel⟩
instance : DecidableRel graph.Adj := by unfold graph; infer_instance
def rotationRows : GraphRotationRows.Rows graph :=
  ⟨rows,by decide +kernel,fun _ _ => Iff.rfl⟩

def vertex : Fin {2*m+1} → Option (FanMiddleRepair.built {r}).V :=
  {vector(vertices)}
def capIndex : Fin {n} → Option (Fin 9) :=
  {cp}
def middleIndex : Fin {n} → Option (Option (FanMiddleRepair.built {r}).V) :=
  {ax}
def middleBoundary : Fin {m} → Fin {n} := {middle_boundary}

set_option maxHeartbeats 2000000 in
-- Check every vertex, overlap and target edge in this finite geometric cover.
def cover : FanMiddleGlue.Cover graph {r} where
  capIndex := capIndex
  middleIndex := middleIndex
  covered := by decide +kernel
  overlap := by decide +kernel
  edges := by decide +kernel

theorem middle_order : ∀ i, middleIndex (middleBoundary i) =
    some (FanMiddleRepair.origin {r} i) := by decide +kernel
theorem equal_ends : middleIndex {far} = some (FanMiddleRepair.origin {r} 0) := by
  decide +kernel
theorem triangle_order : capIndex {g['hub']} = some 6 ∧
    middleIndex {g['hub']} = some (FanMiddleRepair.hub {r}) ∧
    capIndex {g['petals'][-2]} = some 7 ∧
    middleIndex {g['petals'][-2]} = some (FanMiddleRepair.six {r}) := by decide +kernel

private theorem degree_row (v : Fin {n}) : graph.degree v = (rows v).length := by
  rw [← graph.card_neighborSet_eq_degree]
  have h := rotationRows.degree v
  rw [← graph.card_neighborSet_eq_degree] at h
  simpa only [← Nat.card_eq_fintype_card,rotationRows] using h

theorem prescribed_degrees :
    ({'['+','.join(map(str,g['core']))+']'} : List (Fin {n})).map (fun v => graph.degree v) =
      {'['+','.join(map(str,[d]+[5]*(d-5)+[6,5]))+']'} := by
  simp_rw [degree_row]
  decide +kernel

/-- Complete target repair retains the actual cap and ordered middle. -/
theorem reconstruct (cap : FanCapProjection.graph.Coloring Color)
    {{P : List Color → Prop}}
    (domain : ∀ et, P et → et.length = {m} ∧ (0 : Color) ∉ et ∧ et.sum = 0)
    (closed : KempeClosed P) (live : ∃ et, P et) :
    ∃ C : graph.Coloring Color,
      P (trace (List.ofFn fun i => C (middleBoundary i))) ∧
      (∀ v i, capIndex v = some i → C v = cap i) ∧ C {far} = C 2 := by
  obtain ⟨C,D,property,cap_kept,middle_kept⟩ := cover.reconstruct cap domain closed live
  refine ⟨C,?_,cap_kept,?_⟩
  · have same : (fun i => C (middleBoundary i)) =
        (fun i => D (FanMiddleRepair.origin {r} i)) := by
      funext i
      exact middle_kept _ _ (middle_order i)
    rw [same]
    exact property
  · exact (middle_kept {far} (FanMiddleRepair.origin {r} 0) equal_ends).trans
      (middle_kept 2 (FanMiddleRepair.origin {r} 0) (by decide +kernel)).symm

end Degree{d}
'''


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--output', type=Path, required=True)
    args = parser.parse_args()
    if not __debug__:
        raise SystemExit('Run without Python optimization: assertions check geometry.')
    header = '''import MettapediaFourColor.FanMiddleGlue
import MettapediaFourColor.GraphRotationRows

/-!
# Exact fan consumers of uniform middle repair

The five one-six fan disks have hub degrees seven through eleven. Their
complete adjacencies, prescribed interior degrees, shared cap triangle and
ordered middle boundary enter one arbitrary-length constructor theorem.
These are geometric input data, not independent colouring certificates.

The vertex order is the ring-first free completion of the fan. The full
ambient fan law additionally needs a proved supply of the conserved middle
domain; that assertion is not assumed to follow from these consumers.
-/

namespace FourColor.FanMiddleNative

open Color SimpleGraph

set_option maxRecDepth 32768
'''
    args.output.write_text(header + ''.join(section(d) for d in range(7, 12)) +
                           '\nend FourColor.FanMiddleNative\n')


if __name__ == '__main__':
    main()
