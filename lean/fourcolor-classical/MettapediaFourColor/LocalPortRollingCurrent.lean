import MettapediaFourColor.LocalPortRollingSix

/-!
# A linear test on the three sides of the moving triangle
-/
namespace FourColor.Augment.Local.Port.Dual.Rolling
open SimpleGraph Mettapedia.GraphTheory.FourColor RimWord PlanarCuts Moment
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
attribute [local instance] Classical.propDecidable

open Wheel.Parallel Wheel.Parallel.Plate
open SimpleGraphDartRotation ExceptionalCoreOrientation ExceptionalCoreCollision ExceptionalOverlap
namespace Current

abbrev Scores := Fin 3 → Rolling.Site 9 3 → ℤ

def scores (m : Census 9) : Scores := (layout tile).load m

/-- Write A, B and C for the weights on ab, ac and bc.
The fourth vertex is the other common neighbour of b and c. -/
structure Rule (X : Scores) : Prop where
  acrossB : 4 * X 1 (.inl 8) = X 0 (.inr 1) + 2 * X 1 (.inr 2)
  acrossC : 2 * X 2 (.inl 8) = 2 * X 0 (.inr 2) + X 1 (.inr 2)
  near : 2 * X 2 (.inl 2) = X 0 (.inr 2) + 2 * X 1 (.inr 2)
  side : 2 * X 2 (.inl 0) = X 0 (.inr 2) + X 1 (.inr 2)
  otherSide : X 2 (.inl 1) = X 2 (.inl 0)

/-- At the first three hexagons the preceding vertex is a pentagon.
Its incident weight is T. -/
structure Source (X : Scores) : Prop where
  first : X 0 (.inr 2) + 2 * X 0 (.inr 1) = 4 * X 0 (.inl 5)
  second : 2 * X 1 (.inr 2) = 2 * X 0 (.inl 5) + X 0 (.inr 1)

structure Test (Y : Set (Word 9)) : Prop where
  words : ribbon.ByWords Y
  init : ∀ m n, Feasible (layout seed) m → Transmits start.join m n →
    Rule (scores n) ∧ Source (scores n)
  advance : ∀ m n p, Feasible (layout move) m → Transmits before.join m n →
    Transmits after.join m p → occurs n ⊆ Y → Rule (scores n) → Rule (scores p)

def Passed := ∃ Y, Test Y

theorem Test.inductive_law {Y} (test : Test Y) :
    ribbon.ByCounts (fun m => occurs m ⊆ Y ∧ Rule (scores m)) := by
  have a := test.words.counts
  exact {
    start := fun m n g t => ⟨a.start m n g t,(test.init _ _ g t).1⟩
    next := fun m n p g t u h =>
      ⟨a.next m n p g t u h.1,test.advance m n p g t u h.1 h.2⟩
    last := fun m n g t h => a.last m n g t h.1
  }

theorem Passed.long (pass : Passed) : LongTest := by
  obtain ⟨_,test⟩ := pass
  exact .inr ⟨_,test.inductive_law⟩

variable {W : Type} [Fintype W] [DecidableEq W] {H G : SimpleGraph W}
  {P : (W → Ink) → Prop} {A : Window W 9} {i : ℕ}

theorem Passed.on_trace (pass : Passed) (t : ribbon.Trace H G i A) (fail : Failure H G P) :
    Rule (scores (population A P)) := by
  obtain ⟨_,test⟩ := pass
  exact (t.invariant fail test.inductive_law).2

theorem Passed.at_source (pass : Passed) (t : ribbon.Trace H G 0 A) (fail : Failure H G P) :
    Source (scores (population A P)) := by
  obtain ⟨_,test⟩ := pass
  cases t with
  | first loc eq =>
    exact (test.init _ _ (loc.feasible fail)
      (Join.transmits eq (fail.stable.larger loc.shared))).2

end Current

end
end FourColor.Augment.Local.Port.Dual.Rolling
