#!/usr/bin/env python3
"""Emit compact, untrusted face charts for the actual large stopping cut.

The charts retain an original dart for every dual edge and both sides of
every retained incidence. Lean checks those witnesses and the elimination
order. No colouring, successful command sequence or colour-state table is
an input to this generator.
"""
from __future__ import annotations

import argparse
from collections import Counter, defaultdict
import hashlib
import json
from pathlib import Path
import re

import networkx as nx

from alternating_lobe_probe import data
from generate_dual_truncate_certificates import byte_table, paged_table, u16
from generate_stopped_row_geometry import geometry
from stopped_row_repair_probe import small_map

HERE = Path(__file__).resolve().parent
LEAN = HERE.parents[2] / 'lean/mettapedia/Mettapedia/GraphTheory/FourColor'


def byte_values(text, name):
    match = re.search(r'def ' + re.escape(name) + r'\s*: ByteArray := ByteArray.mk #\[(.*?)\]',
                      text, re.S)
    assert match is not None, name
    return list(map(int, re.findall(r'\d+', match.group(1))))


def charts():
    case = next(c for c in json.loads((HERE / 'stopped-row-command-inputs.json').read_text())['cases']
                if c['id'] == 'Residual228')
    assert hashlib.sha256(case['source_rotation'].encode()).hexdigest() == case['source_rotation_sha256']
    src = geometry(case['source_rotation'])
    graph, _, rho, _ = data(case['source_rotation'])
    cut = set(case['row'])
    kept = sorted(set(graph) - cut)
    vertex_index = {v: i for i, v in enumerate(kept)}
    _, left, right, _, _ = small_map(graph, rho, case['row'], case['shift'])
    redirect = {}
    for i in range(len(left)):
        j = (i + case['shift']) % len(left)
        redirect[left[i], case['row'][2*i]] = right[j]
        redirect[right[j], case['row'][2*j+1]] = left[i]
    small_rows = [[vertex_index[redirect.get((v, w), w)] for w in src['tables']['rows'][v]]
                  for v in kept]
    sm = geometry(';'.join(','.join(map(str, row)) for row in small_rows))
    atlas = (LEAN / 'StoppedRowResidualGeometry.lean').read_text()
    assert byte_values(atlas.split('namespace Smaller')[0], 'faceWord') == src['labels']
    assert byte_values(atlas.split('namespace Smaller')[1], 'faceWord') == sm['labels']
    mates = [src['tables']['mates'][2*i] + 256*src['tables']['mates'][2*i+1]
             for i in range(3*len(graph))]
    sm_mates = [sm['tables']['mates'][2*i] + 256*sm['tables']['mates'][2*i+1]
                for i in range(3*len(small_rows))]
    caps = sorted(nx.connected_components(graph.subgraph(kept)), key=min)
    assert len(caps) == 2 and [len(vs) for vs in caps] == [96, 96]
    side = [0] * len(graph)
    for s, vs in enumerate(caps):
        for v in vs:
            side[v] = s + 1
    orders, uppers, witnesses, inverses, small_faces, stats = [], [], [], [], [], []
    for s, vs in enumerate(caps):
        dual = nx.Graph()
        edge_dart = {}
        correspondence = defaultdict(set)
        for v in sorted(vs):
            for slot in range(3):
                d = 3*v + slot
                f, g = src['labels'][d], src['labels'][mates[d]]
                dual.add_edge(f, g)
                edge_dart.setdefault(tuple(sorted((f, g))), d)
                e = 3*vertex_index[v] + slot
                correspondence[f].add(sm['labels'][e])
                correspondence[g].add(sm['labels'][sm_mates[e]])
        assert len(dual) == 58 and dual.number_of_edges() == 153
        assert all(len(values) == 1 for values in correspondence.values())
        work = dual.copy()
        order, degrees = [], []
        while work:
            eligible = [v for v in work if work.degree(v) <= 3]
            assert eligible, ('unpeeled cap', s, sorted(work))
            v = min(eligible, key=lambda v: (work.degree(v), v))
            degrees.append(work.degree(v))
            order.append(v)
            work.remove_node(v)
        idx = {f: i for i, f in enumerate(order)}
        upper, witness = [], []
        for i, f in enumerate(order):
            later = sorted(idx[g] for g in dual[f] if idx[g] > i)
            assert len(later) <= 3
            upper.extend(later + [255] * (3-len(later)))
            witness.extend([edge_dart[tuple(sorted((f, order[j])))] for j in later] +
                           [65535] * (3-len(later)))
        inverse = [idx.get(f, 255) for f in range(len(src['representatives']))]
        mapped = [next(iter(correspondence[f])) for f in order]
        # Replay every original incidence, including each exposed port.
        for v in vs:
            for slot in range(3):
                d = 3*v + slot
                a, b = idx[src['labels'][d]], idx[src['labels'][mates[d]]]
                assert b in upper[3*a:3*a+3] or a in upper[3*b:3*b+3]
                e = 3*vertex_index[v] + slot
                assert mapped[a] == sm['labels'][e]
                assert mapped[b] == sm['labels'][sm_mates[e]]
        orders.extend(order)
        uppers.extend(upper)
        witnesses.extend(witness)
        inverses.extend(inverse)
        small_faces.extend(mapped)
        stats.append(dict(vertices=len(order), edges=dual.number_of_edges(),
                          later_neighbours=dict(sorted(Counter(degrees).items()))))
    return case, (side, orders, uppers, witnesses, inverses, small_faces), stats


BODY = '''
/-- Boolean folding avoids constructing a large nested universal decider.
The interpretation below remains a kernel proof of each stated predicate. -/
class Enumeration (A : Type) where
  values : List A
  complete : ∀ a, a ∈ values

instance (n : Nat) : Enumeration (Fin n) :=
  ⟨List.finRange n, by simp⟩

instance {A B : Type} [Enumeration A] [Enumeration B] : Enumeration (A × B) :=
  ⟨Enumeration.values.product Enumeration.values, fun a =>
    List.mem_product.mpr ⟨Enumeration.complete a.1, Enumeration.complete a.2⟩⟩

def allChecked {A : Type} [Enumeration A] (p : A → Prop) [DecidablePred p] : Bool :=
  Enumeration.values.all (fun a => decide (p a))

theorem allChecked_sound {A : Type} [Enumeration A] (p : A → Prop) [DecidablePred p]
    (h : allChecked p = true) : ∀ a, p a := by
  intro a
  exact of_decide_eq_true ((List.all_eq_true.mp h) a (Enumeration.complete a))

def inside (s : Fin 2) (v : Fin 228) : Prop :=
  (sideWord.get! v.val).toNat = s.val + 1

instance (s : Fin 2) : DecidablePred (inside s) := fun v =>
  inferInstanceAs (Decidable ((sideWord.get! v.val).toNat = s.val + 1))

def face (s : Fin 2) (v : Fin 58) : Fin 116 :=
  Fin.ofNat 116 ((faceWord.get! (58*s.val + v.val)).toNat)

def indexOf (s : Fin 2) (f : Fin 116) : Nat :=
  (inverseWord.get! (116*s.val + f.val)).toNat

def localFace (s : Fin 2) (f : Fin 116) : Fin 58 := Fin.ofNat 58 (indexOf s f)

def upper (s : Fin 2) (v : Fin 58) (j : Fin 3) : Nat :=
  (upperWord.get! (174*s.val + 3*v.val + j.val)).toNat

def graph (s : Fin 2) : SimpleGraph (Fin 58) := forwardGraph (upper s)

instance (s : Fin 2) : DecidableRel (graph s).Adj := inferInstanceAs
  (DecidableRel (forwardGraph (upper s)).Adj)

def witness (s : Fin 2) (v : Fin 58) (j : Fin 3) : Source.RS.D :=
  position 228 (witnessTable.read (174*s.val + 3*v.val + j.val))

def mappedFace (s : Fin 2) (v : Fin 58) : Fin 98 :=
  Fin.ofNat 98 ((mappedFaceWord.get! (58*s.val + v.val)).toNat)

def smallerDart (d : Source.RS.D) : Smaller.RS.D :=
  (Fin.ofNat 192 (chart.read d.1.val), d.2)

theorem partition_checked : ∀ v : Fin 228,
    keep v ↔ inside 0 v ∨ inside 1 v := by
  exact allChecked_sound _ (by decide +kernel)

theorem intact_side_checked : ∀ s : Fin 2, ∀ d : Source.RS.D,
    inside s d.1 → keep (Source.RS.alpha d).1 → inside s (Source.RS.alpha d).1 := by
  have h := allChecked_sound
    (fun x : Fin 2 × Source.RS.D => inside x.1 x.2.1 →
      keep (Source.RS.alpha x.2).1 → inside x.1 (Source.RS.alpha x.2).1)
    (by decide +kernel)
  exact fun s d => h (s, d)

theorem higher_checked : ∀ s v j, upper s v j < 58 → v.val < upper s v j := by
  have h := allChecked_sound
    (fun x : Fin 2 × (Fin 58 × Fin 3) => upper x.1 x.2.1 x.2.2 < 58 →
      x.2.1.val < upper x.1 x.2.1 x.2.2) (by decide +kernel)
  exact fun s v j => h (s, (v, j))

theorem face_index_checked :
    (∀ s v, localFace s (face s v) = v) ∧
    (∀ s f, indexOf s f < 58 → face s (localFace s f) = f) := by
  have h1 := allChecked_sound
    (fun x : Fin 2 × Fin 58 => localFace x.1 (face x.1 x.2) = x.2) (by decide +kernel)
  have h2 := allChecked_sound
    (fun x : Fin 2 × Fin 116 => indexOf x.1 x.2 < 58 →
      face x.1 (localFace x.1 x.2) = x.2) (by decide +kernel)
  exact ⟨fun s v => h1 (s, v), fun s f => h2 (s, f)⟩

theorem edges_checked : ∀ s : Fin 2, ∀ d : Source.RS.D, inside s d.1 →
    indexOf s (Source.faceLabel d) < 58 ∧
    indexOf s (Source.faceLabel (Source.RS.alpha d)) < 58 ∧
    (graph s).Adj (localFace s (Source.faceLabel d))
      (localFace s (Source.faceLabel (Source.RS.alpha d))) := by
  have h := allChecked_sound
    (fun x : Fin 2 × Source.RS.D => inside x.1 x.2.1 →
      indexOf x.1 (Source.faceLabel x.2) < 58 ∧
      indexOf x.1 (Source.faceLabel (Source.RS.alpha x.2)) < 58 ∧
      (graph x.1).Adj (localFace x.1 (Source.faceLabel x.2))
        (localFace x.1 (Source.faceLabel (Source.RS.alpha x.2)))) (by decide +kernel)
  exact fun s d => h (s, d)

theorem witnesses_checked : ∀ s v j, upper s v j < 58 →
    inside s (witness s v j).1 ∧
    ((Source.faceLabel (witness s v j) = face s v ∧
      Source.faceLabel (Source.RS.alpha (witness s v j)) =
        face s (Fin.ofNat 58 (upper s v j))) ∨
     (Source.faceLabel (witness s v j) = face s (Fin.ofNat 58 (upper s v j)) ∧
      Source.faceLabel (Source.RS.alpha (witness s v j)) = face s v)) := by
  have h := allChecked_sound
    (fun x : Fin 2 × (Fin 58 × Fin 3) =>
      let s := x.1; let v := x.2.1; let j := x.2.2
      upper s v j < 58 → inside s (witness s v j).1 ∧
        ((Source.faceLabel (witness s v j) = face s v ∧
          Source.faceLabel (Source.RS.alpha (witness s v j)) =
            face s (Fin.ofNat 58 (upper s v j))) ∨
         (Source.faceLabel (witness s v j) = face s (Fin.ofNat 58 (upper s v j)) ∧
          Source.faceLabel (Source.RS.alpha (witness s v j)) = face s v))) (by decide +kernel)
  exact fun s v j => h (s, (v, j))

theorem mapped_faces_checked : ∀ s : Fin 2, ∀ d : Source.RS.D, inside s d.1 →
    mappedFace s (localFace s (Source.faceLabel d)) = Smaller.faceLabel (smallerDart d) ∧
    mappedFace s (localFace s (Source.faceLabel (Source.RS.alpha d))) =
      Smaller.faceLabel (Smaller.RS.alpha (smallerDart d)) := by
  have h := allChecked_sound
    (fun x : Fin 2 × Source.RS.D => inside x.1 x.2.1 →
      mappedFace x.1 (localFace x.1 (Source.faceLabel x.2)) =
        Smaller.faceLabel (smallerDart x.2) ∧
      mappedFace x.1 (localFace x.1 (Source.faceLabel (Source.RS.alpha x.2))) =
        Smaller.faceLabel (Smaller.RS.alpha (smallerDart x.2))) (by decide +kernel)
  exact fun s d => h (s, d)

/-- Every charted adjacency is witnessed by an actual retained source edge,
and every such incidence appears. Exposed ports are included. -/
theorem edge_reading (s : Fin 2) (u v : Fin 58) :
    (graph s).Adj u v ↔ ∃ d : Source.RS.D, inside s d.1 ∧
      ((Source.faceLabel d = face s u ∧ Source.faceLabel (Source.RS.alpha d) = face s v) ∨
       (Source.faceLabel d = face s v ∧ Source.faceLabel (Source.RS.alpha d) = face s u)) := by
  constructor
  · intro h
    obtain ⟨j, hj⟩ := h.2
    rcases hj with hj | hj
    · have he : Fin.ofNat 58 (upper s u j) = v := by
        apply Fin.ext
        simp [hj]
      obtain ⟨hi, hw⟩ := witnesses_checked s u j (hj ▸ v.isLt)
      exact ⟨witness s u j, hi, by simpa only [he] using hw⟩
    · have he : Fin.ofNat 58 (upper s v j) = u := by
        apply Fin.ext
        simp [hj]
      obtain ⟨hi, hw⟩ := witnesses_checked s v j (hj ▸ u.isLt)
      exact ⟨witness s v j, hi, by simpa only [he, or_comm] using hw⟩
  · rintro ⟨d, hd, h⟩
    have ha := (edges_checked s d hd).2.2
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · simpa only [h1, h2, face_index_checked.1] using ha
    · have hb : (graph s).Adj v u := by
        simpa only [h1, h2, face_index_checked.1] using ha
      exact hb.symm

theorem orbit_face_eq_iff (d : Source.RS.D) (f : Fin 116) :
    dartOrbitFace Source.RS d = Source.reading.faces.symm f ↔ Source.faceLabel d = f := by
  have h : Source.reading.faces (dartOrbitFace Source.RS d) = Source.faceLabel d := rfl
  constructor
  · intro he
    rw [← h, he, Equiv.apply_symm_apply]
  · intro he
    apply Source.reading.faces.injective
    rw [h, he, Equiv.apply_symm_apply]

/-- The graph is a literal subgraph of the original quotient facial dual,
with its original cut incidences, rather than an inferred abstract shape. -/
theorem literal_edge_reading (s : Fin 2) (u v : Fin 58) :
    (graph s).Adj u v ↔ ∃ d : Source.RS.D, inside s d.1 ∧
      ((dartOrbitFace Source.RS d = Source.reading.faces.symm (face s u) ∧
        dartOrbitFace Source.RS (Source.RS.alpha d) = Source.reading.faces.symm (face s v)) ∨
       (dartOrbitFace Source.RS d = Source.reading.faces.symm (face s v) ∧
        dartOrbitFace Source.RS (Source.RS.alpha d) = Source.reading.faces.symm (face s u))) := by
  simp only [orbit_face_eq_iff]
  exact edge_reading s u v

/-- Every pair of proper four-colour witnesses on either actual cap has a
finite history of ordinary component switches. No successful history is supplied. -/
theorem kempe_connected (s : Fin 2) (C D : (graph s).Coloring Color) :
    D ∈ (graph s).KempeClosure C :=
  forward_connected (upper s) (higher_checked s) (by decide +kernel) C D

end Mettapedia.GraphTheory.FourColor.StoppedCapDuals
'''


def emit():
    case, (side, faces, upper, witnesses, inverse, mapped), stats = charts()
    text = '''import Mettapedia.GraphTheory.Kempe.OrderedElimination
import Mettapedia.GraphTheory.FourColor.StoppedRowResidualGeometry

/-! # Actual face graphs of the two exposed stopping caps

Compact geometry charts retain every original source incidence and its
smaller-map face correspondence. Each cap has a complete low-degree
elimination order, so all its proper four-colourings are Kempe connected.
Transport into physical edge repairs and universal ring reconstruction
remain separate obligations.
-/

namespace Mettapedia.GraphTheory.FourColor.StoppedCapDuals

open Mettapedia.GraphTheory.Kempe.OrderedElimination
open CubicRotationByteCertificate GoertzelV24FaceOrbitIncidence
open StoppedRowResidualGeometry StoppedRowCommandConsumers.Residual228

set_option maxRecDepth 100000
set_option maxHeartbeats 20000000

'''
    for name, values in [('sideWord', side), ('faceWord', faces), ('upperWord', upper),
                         ('inverseWord', inverse), ('mappedFaceWord', mapped)]:
        text += byte_table(name, values)
    split = BODY.index('/-- Every charted adjacency')
    data_text = text + paged_table('witnessTable', u16(witnesses)) + BODY[:split]
    data_text += '\nend Mettapedia.GraphTheory.FourColor.StoppedCapDuals\n'
    proof_text = '''import Mettapedia.GraphTheory.FourColor.StoppedCapDualData

/-! # Exact cap readings and universal face recolouring

The verified geometric charts interpret all original incidences, including
ports. Low-degree lifting connects every pair of proper cap colourings.
Physical repair and full ring reconstruction are separate consumers.
-/

namespace Mettapedia.GraphTheory.FourColor.StoppedCapDuals

open Mettapedia.GraphTheory.Kempe.OrderedElimination
open CubicRotationByteCertificate GoertzelV24FaceOrbitIncidence
open StoppedRowResidualGeometry StoppedRowCommandConsumers.Residual228

''' + BODY[split:]
    receipt = dict(classification='INDEPENDENT_ACTUAL_CAP_GEOMETRY_REPLAY',
                   source_rotation_sha256=case['source_rotation_sha256'],
                   caps=stats, original_incidence_coverage=True,
                   source_face_atlas_matched=True, smaller_face_atlas_matched=True,
                   consistent_cap_face_correspondence=True,
                   geometry_chart_bytes=sum(map(len, [side, faces, upper, inverse, mapped])) + 2*len(witnesses),
                   new_colouring_table_bytes=0,
                   scope='Cap geometry and elimination only; no physical repair or universal stopping law is inferred.')
    return {'StoppedCapDualData.lean': data_text, 'StoppedCapDuals.lean': proof_text}, receipt


if __name__ == '__main__':
    parser = argparse.ArgumentParser()
    parser.add_argument('--output-directory', type=Path)
    parser.add_argument('--check', action='store_true')
    parser.add_argument('--receipt', type=Path)
    args = parser.parse_args()
    files, receipt = emit()
    if args.check:
        for name, text in files.items():
            assert text == (LEAN / name).read_text()
    if args.output_directory:
        args.output_directory.mkdir(parents=True, exist_ok=True)
        for name, text in files.items():
            (args.output_directory / name).write_text(text)
    if args.receipt:
        args.receipt.write_text(json.dumps(receipt, indent=2) + '\n')
    print(json.dumps(receipt, indent=2))
