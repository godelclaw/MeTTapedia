import MettapediaFourColor.LocalPortTwoTails

/-!
# Three initial segments for a wheel with two sixes

Take the hub colour A from slot zero. In 565 use A B c B A.
In 5556 and 656 use A B c d B A. Pick distinct colours u,v away
from A,B with u different from c and v different from d. This
colours 656 by u,B,v and 5556 by v,u,B,v. Thus the same choice
supplies either kind of endpoint condition for the remaining path.
-/
namespace FourColor.Augment.Local.Port.Wheel.TwoRuns
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open ExceptionalCoreOrientation ExceptionalOverlap EvenWheelBoundaryReading
open FourColor.Augment.Local.Port.Dual RimWord
open Fin.NatCast
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
attribute [local instance] Classical.propDecidable
set_option maxSynthPendingDepth 10

private theorem short (A B c : Ink) :
    ∃ u v : Ink, u ≠ A ∧ u ≠ B ∧ v ≠ A ∧ v ≠ B ∧ v ≠ c ∧ u ≠ v := by
  revert A B c
  decide +kernel

theorem orient (A B c d : Ink) (cd : c ≠ d) :
    ∃ u v : Ink, u ≠ A ∧ u ≠ B ∧ u ≠ c ∧ v ≠ A ∧ v ≠ B ∧ v ≠ d ∧ u ≠ v := by
  revert A B c d
  decide +kernel

/-- All indices are zero based. The first and last arguments of
each constructor are determined by the two numbers of pairs. -/
inductive Shape : ℕ → ℕ → ℕ → Prop
  | flanks (r s : ℕ) : Shape (3 + 2 * r + 2 * s + 1) 1 (3 + 2 * r)
  | triple (r s : ℕ) : Shape (4 + 2 * r + 2 * s + 1) 3 (4 + 2 * r)
  | single (r : ℕ) : Shape (2 + 2 * r + 1) 0 2

def offset (a : ℕ) := if a = 1 then 4 else 5

variable {N a b : ℕ} {w : ℕ → Ink}

theorem Shape.paint (shape : Shape N a b) (proper : ∀ i, w i ≠ w (i + 1))
    (pins : w (offset a - 1) = w 1) (stripe : Stripe w (offset a) (N + 2)) :
    Painted N a b w := by
  have B : w 1 ≠ w 0 := (proper 0).symm
  have left : w 1 ≠ w 2 := proper 1
  cases shape with
  | flanks r s =>
    change w 3 = w 1 at pins
    have right : w 4 = w 0 := stripe 4 (by decide) (by omega) rfl
    obtain ⟨u,v,ua,ub,va,vb,vc,uv⟩ := short (w 0) (w 1) (w 2)
    let f (t : ℕ) := if t = 1 then v else u
    apply close (i := 2) (by omega) f
    · intro t h
      constructor
      · interval_cases t <;> first | exact ua | exact va
      intro j lo hi
      have top : j ≤ 4 := by unfold start at hi; split_ifs at hi <;> omega
      interval_cases t <;> interval_cases j <;> simp only [f,start] at * <;>
        first | exact ua | exact ub | exact va | exact vb | exact vc |
          rw [pins]; assumption | rw [right]; assumption | split_ifs at lo hi <;> omega
    · intro t h
      interval_cases t <;> first | exact uv | exact uv.symm
    exact through_six (i := 2) (r := r) (s := s) (by decide) (by omega) (by omega) stripe u
  | triple r s =>
    change w 4 = w 1 at pins
    have right : w 5 = w 0 := stripe 5 (by decide) (by omega) rfl
    have bd : w 1 ≠ w 3 := pins ▸ (proper 3).symm
    obtain ⟨u,v,ua,ub,uc,va,vb,vd,uv⟩ := orient (w 0) (w 1) (w 2) (w 3) (proper 2)
    let f (t : ℕ) := if t = 1 then u else if t = 2 then w 1 else v
    apply close (i := 3) (by omega) f
    · intro t h
      constructor
      · interval_cases t <;> first | exact ua | exact va | exact B
      intro j lo hi
      have top : j ≤ 5 := by unfold start at hi; split_ifs at hi <;> omega
      interval_cases t <;> interval_cases j <;> simp only [f,start] at * <;>
        first | exact ua | exact ub | exact uc | exact va | exact vb | exact vd |
          exact left | exact bd | rw [pins]; assumption | rw [right]; assumption |
          split_ifs at lo hi <;> omega
    · intro t h
      interval_cases t <;> first | exact uv.symm | exact ub | exact vb.symm
    exact through_six (i := 3) (r := r) (s := s) (by decide) (by omega) (by omega) stripe v
  | single r =>
    change w 4 = w 1 at pins
    have right : w 5 = w 0 := stripe 5 (by decide) (by omega) rfl
    have bd : w 1 ≠ w 3 := pins ▸ (proper 3).symm
    obtain ⟨u,v,ua,ub,uc,va,vb,vd,uv⟩ := orient (w 0) (w 1) (w 2) (w 3) (proper 2)
    let f (t : ℕ) := if t = 0 then u else if t = 1 then w 1 else v
    apply close (i := 2) (by omega) f
    · intro t h
      constructor
      · interval_cases t <;> first | exact ua | exact va | exact B
      intro j lo hi
      have top : j ≤ 5 := by unfold start at hi; split_ifs at hi <;> omega
      interval_cases t <;> interval_cases j <;> simp only [f,start] at * <;>
        first | exact ua | exact ub | exact uc | exact va | exact vb | exact vd |
          exact left | exact bd | rw [pins]; assumption | rw [right]; assumption |
          split_ifs at lo hi <;> omega
    · intro t h
      interval_cases t <;> first | exact ub | exact vb.symm
    exact through_pairs (r := r) rfl stripe uv.symm

end
end FourColor.Augment.Local.Port.Wheel.TwoRuns
