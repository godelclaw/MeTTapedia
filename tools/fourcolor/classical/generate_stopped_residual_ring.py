#!/usr/bin/env python3
"""Generate an exact ordered ring reading of the retained residual source.

Only cyclic adjacency and the existing cut order are inputs. Compact inverse
charts let Lean verify bijections linearly rather than searching dart pairs.
No colour witness or recolouring history is generated.
"""
from __future__ import annotations

import argparse
import hashlib
import json
from pathlib import Path
import re

from generate_dual_truncate_certificates import byte_table, paged_table, u16

HERE = Path(__file__).resolve().parent
LEAN = HERE.parents[2] / 'lean/mettapedia/Mettapedia/GraphTheory/FourColor'

ENUMERATIONS = '''
instance : StoppedCapDuals.Enumeration Bool :=
  ⟨[false, true], by intro b; cases b <;> simp⟩

instance {A B : Type} [StoppedCapDuals.Enumeration A] [StoppedCapDuals.Enumeration B] :
    StoppedCapDuals.Enumeration (A ⊕ B) :=
  ⟨(StoppedCapDuals.Enumeration.values.map Sum.inl) ++
      (StoppedCapDuals.Enumeration.values.map Sum.inr), by
    intro x
    cases x with
    | inl a => exact List.mem_append_left _ (List.mem_map.mpr
        ⟨a, StoppedCapDuals.Enumeration.complete a, rfl⟩)
    | inr b => exact List.mem_append_right _ (List.mem_map.mpr
        ⟨b, StoppedCapDuals.Enumeration.complete b, rfl⟩)⟩

def inverseVertex (v : Fin 228) : ZigzagRing.Vtx 18 :=
  if (chart.read v.val) % 2 = 0 then .inl (Fin.ofNat 18 (chart.read v.val / 2))
  else .inr (Fin.ofNat 18 (chart.read v.val / 2))

def inverseDart (d : RS.D) : ZigzagRing.AllDart 18 :=
  let j := (inverseDartWord.get! (index d)).toNat
  let i := Fin.ofNat 18 j
  if j < 18 then .inl (.inl (i, false))
  else if j < 36 then .inl (.inl (i, true))
  else if j < 54 then .inl (.inr (i, false))
  else if j < 72 then .inl (.inr (i, true))
  else if j < 90 then .inr (.inl i)
  else .inr (.inr i)

theorem vertex_left_inverse : Function.LeftInverse inverseVertex rawVertex := by
  exact StoppedCapDuals.allChecked_sound _ (by decide +kernel)

theorem vertex_right_inverse : ∀ v : Fin 228, ¬ keep v → rawVertex (inverseVertex v) = v := by
  exact StoppedCapDuals.allChecked_sound _ (by decide +kernel)

theorem vertex_checked :
    (∀ v, insideKeep (rawVertex v)) ∧ Function.Injective rawVertex ∧
      (∀ v : Fin 228, insideKeep v → ∃ w, rawVertex w = v) := by
  have h := StoppedCapDuals.allChecked_sound (fun v => ¬ keep (rawVertex v))
    (by decide +kernel)
  refine ⟨fun v => (inside_iff _).mpr (h v), vertex_left_inverse.injective, ?_⟩
  intro v hv
  exact ⟨inverseVertex v, vertex_right_inverse v ((inside_iff _).mp hv)⟩

theorem dart_left_inverse : Function.LeftInverse inverseDart rawDart := by
  exact StoppedCapDuals.allChecked_sound _ (by decide +kernel)

theorem dart_right_inverse : ∀ d : RS.D, ¬ keep d.1 → rawDart (inverseDart d) = d := by
  exact StoppedCapDuals.allChecked_sound _ (by decide +kernel)

theorem darts_checked :
    (∀ d, insideKeep (RS.vertOf (rawDart d))) ∧ Function.Injective rawDart ∧
      (∀ d : RS.D, insideKeep (RS.vertOf d) → ∃ w, rawDart w = d) := by
  have h := StoppedCapDuals.allChecked_sound (fun d => ¬ keep (rawDart d).1)
    (by decide +kernel)
  refine ⟨fun d => (inside_iff _).mpr (h d), dart_left_inverse.injective, ?_⟩
  intro d hd
  exact ⟨inverseDart d, dart_right_inverse d ((inside_iff _).mp hd)⟩

theorem incidence_checked :
    (∀ i, insideKeep (RS.vertOf (RS.alpha (rawDart (.inl i))))) ∧
      (∀ b, ¬ insideKeep (RS.vertOf (RS.alpha (rawDart (.inr b))))) ∧
      (∀ i, rawDart (.inl (piece.interiorAlpha i)) = RS.alpha (rawDart (.inl i))) ∧
      (∀ d, rawVertex (piece.vertOf d) = RS.vertOf (rawDart d)) ∧
      (∀ d, rawDart (piece.rho d) = RS.rho (rawDart d)) := by
  have hi := StoppedCapDuals.allChecked_sound
    (fun i => ¬ keep (RS.vertOf (RS.alpha (rawDart (.inl i))))) (by decide +kernel)
  have hb := StoppedCapDuals.allChecked_sound
    (fun b => keep (RS.vertOf (RS.alpha (rawDart (.inr b))))) (by decide +kernel)
  refine ⟨fun i => (inside_iff _).mpr (hi i),
    fun b h => ((inside_iff _).mp h) (hb b), ?_, ?_, ?_⟩
  all_goals exact StoppedCapDuals.allChecked_sound _ (by decide +kernel)
'''


def emit():
    source = HERE / 'stopped-row-command-inputs.json'
    case = next(c for c in json.loads(source.read_text())['cases'] if c['id'] == 'Residual228')
    raw = [list(map(int, row.split(','))) for row in case['source_rotation'].split(';')]
    assert hashlib.sha256(case['source_rotation'].encode()).hexdigest() == case['source_rotation_sha256']
    row = case['row']
    assert len(raw) == 228 and len(row) == len(set(row)) == 36
    width = 18
    darts = []
    for group in range(6):
        for i in range(width):
            if group == 0: v, w = row[2*i], row[2*i+1]
            elif group == 1: v, w = row[2*i+1], row[2*i]
            elif group == 2: v, w = row[2*i+1], row[(2*i+2) % 36]
            elif group == 3: v, w = row[(2*i+2) % 36], row[2*i+1]
            elif group == 4:
                v = row[2*i]; w = next(w for w in raw[v] if w not in row)
            else:
                v = row[2*i+1]; w = next(w for w in raw[v] if w not in row)
            darts.append(3*v + raw[v].index(w))
    assert set(darts) == {3*v+i for v in row for i in range(3)}
    mate = lambda d: 3*raw[d//3][d % 3] + raw[raw[d//3][d % 3]].index(d//3)
    rotate = lambda d: 3*(d//3) + (d % 3+1) % 3
    for i in range(width):
        assert mate(darts[i]) == darts[width+i]
        assert mate(darts[2*width+i]) == darts[3*width+i]
        assert rotate(darts[4*width+i]) == darts[i]
        assert rotate(darts[i]) == darts[3*width+(i-1) % width]
        assert rotate(darts[3*width+i]) == darts[4*width+(i+1) % width]
        assert rotate(darts[width+i]) == darts[2*width+i]
        assert rotate(darts[2*width+i]) == darts[5*width+i]
        assert rotate(darts[5*width+i]) == darts[width+i]
    inverse = [255] * 684
    for i, d in enumerate(darts): inverse[d] = i
    template = (LEAN / 'StoppedRowC32RingOccurrence.lean').read_text()
    template = template.replace('StoppedRowC32RingOccurrence', 'StoppedResidualRingOccurrence')
    template = template.replace('StoppedRowC32UniversalRepair', 'StoppedCapUniversalRepair')
    template = template.replace('StoppedRowCommandConsumers.ChordedC32', 'StoppedRowCommandConsumers.Residual228')
    template = re.sub(r'\b32\b', '228', template)
    template = re.sub(r'\b6\b', '18', template)
    for before, after in [('12 + i.val', '36 + i.val'), ('18 + i.val', '18 + i.val'),
                          ('24 + i.val', '72 + i.val'), ('30 + i.val', '90 + i.val')]:
        template = template.replace(before, after)
    # The old width-six true internal-right group was at offset eighteen.
    template = template.replace('| .inl (.inr (i, true)) => 18 + i.val',
                                '| .inl (.inr (i, true)) => 54 + i.val')
    start = template.index('/-- Actual ambient dart indices')
    end = template.index('\nnoncomputable def vertices', start)
    chart = paged_table('dartTable', u16(darts)) + byte_table('inverseDartWord', inverse)
    chart += '\ndef rawDart (d : ZigzagRing.AllDart 18) : RS.D :=\n  position 228 (dartTable.read (dartIndex d))\n'
    template = template[:start] + chart + '\n' + ENUMERATIONS + template[end:]
    template = template.replace('obtain ⟨_, full, _, _, _, _, hc⟩', 'obtain ⟨_, full, _, _, _, hc⟩')
    template = template.replace('The twelve deleted source vertices are an exact width-six open ring.',
                                'The thirty-six deleted source vertices are an exact width-eighteen open ring.')
    template = template.replace('original twelve ordered cut darts', 'original thirty-six ordered cut darts')
    return template


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--check', action='store_true')
    args = parser.parse_args()
    target = LEAN / 'StoppedResidualRingOccurrence.lean'
    text = emit()
    if args.check:
        assert target.read_text() == text, 'Generated source differs'
        print('Exact residual ring chart replay passed: 108 darts; 900 geometry bytes; no colouring data.')
    else:
        target.write_text(text)


if __name__ == '__main__':
    main()
