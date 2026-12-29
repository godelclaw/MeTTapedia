import MettapediaFourColor.LocalPortJunctionOctagon
import MettapediaFourColor.LocalPortPlateContract

/-!
# Reading a punctured disk from its rotation rows

One order of the internal vertices serves for both directions.
For a restricted entrance, omit a cell and keep every other
constraint from the same rows. For an unrestricted entrance,
read nothing. The exit colours all the internal vertices.
-/
namespace FourColor.Augment.Local.Port.Wheel.Parallel.Plate
open SimpleGraph Mettapedia.GraphTheory.FourColor
open FourColor.Augment.Local.Port.Dual RimWord
open SimpleGraphDartRotation
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096

variable (P : Plate)

/-- List the colours already fixed when this cell is reached. -/
def steps (seen : List P.Cell) : List P.Cell → List (Pick P.k)
  | [] => []
  | i :: is =>
      ⟨i.val, (seen.filter fun j => P.AtCell i (P.base j)).map Fin.val,
        (List.finRange P.k).filter fun j => P.AtCell i (P.rim j)⟩ :: steps (i :: seen) is

def initial (order : List P.Cell) (j : P.Cell) (restricted : Bool) :=
  if restricted then P.steps [] (order.erase j) else []

def handoff {k : ℕ} [NeZero k] (entry exit : List (Pick (k + 1))) (r : ℕ) :=
  Ternary.check k (Ternary.away k (Pick.mask entry (fun _ => 0)) |||
    Ternary.sweep k (Pick.mask exit (fun _ => 0)) (Ternary.rounds k r))

theorem follow {k : ℕ} [NeZero k] (entry exit : List (Pick (k + 1))) (r : ℕ)
    (read : Pick.ready [] entry) (ok : Pick.fresh exit) (test : handoff entry exit r = 0) :
    ∀ w, Proper w → Pick.Fills entry w → Reaches (Pick.Fills exit) w :=
  Pick.solve_from entry exit read ok (Ternary.rounds k r) test

def RadiusTwo (c : P.Cell) :=
  ∀ i, i = c ∨ (P.AtCell i (P.base c) ∧ P.AtCell c (P.base i)) ∨
    ∃ j, P.AtCell i (P.base j) ∧ P.AtCell j (P.base c) ∧
      P.AtCell c (P.base j) ∧ P.AtCell j (P.base i)

instance (c : P.Cell) : Decidable (P.RadiusTwo c) := by unfold RadiusTwo; infer_instance

scoped instance : Decidable P.Boundary :=
  decidable_of_iff
    ((∀ j, ∃ c, P.Step c (P.rim (j+1)) (P.rim j)) ∧
    (∀ c i, (∃ d, P.tip c i = P.base d) ∨ (∃ d, P.tip c (P.succ c i) = P.base d) ∨
      ∃ j, P.tip c (P.succ c i) = P.rim j ∧ P.tip c i = P.rim (j+1)) ∧
    (∀ i j, i ≠ j → P.Short (P.base i) (P.base j)) ∧
    (∀ c j, P.Short (P.base c) (P.rim j) ∨
      P.Passage (P.rim j) (P.base c) ∨ P.Passage (P.base c) (P.rim j)) ∧
    (∀ i j, P.Short (P.rim j) (P.rim (i+1)) ∧ j ≠ i+1 ∨
      P.Short (P.rim (j+1)) (P.rim i) ∧ j+1 ≠ i ∨
      P.Passage (P.rim j) (P.rim (i+1)) ∨ P.Passage (P.rim (i+1)) (P.rim j) ∨
      P.Passage (P.rim (j+1)) (P.rim i) ∨ P.Passage (P.rim i) (P.rim (j+1))))
    ⟨fun h => ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2⟩,
      fun h => ⟨h.order,h.complete,h.distinct,h.outer,h.directed⟩⟩

theorem punctured (c j : P.Cell) (order : List P.Cell) (restricted : Bool)
    (room : P.Boundary) (inward : P.RadiusTwo c)
    (mirrored : P.mirrors) (back : P.back.Boundary) (outward : P.back.RadiusTwo c)
    (high : 7 ≤ P.count c) (low : P.count j ≤ 6) (spoke : P.AtCell c (P.base j))
    (entrance : P.Reads j (P.initial order j restricted))
    (exit : P.Covers (P.steps [] order))
    (solve : ∀ w, Proper w → Pick.Fills (P.initial order j restricted) w →
      Reaches (Pick.Fills (P.steps [] order)) w) : P.Contract :=
  ⟨room,Junction.connectedVia P c inward,mirrored,back,
    Junction.connectedVia P.back c outward,c,j,_,_,high,low,spoke,entrance,exit,solve⟩

end
end FourColor.Augment.Local.Port.Wheel.Parallel.Plate
