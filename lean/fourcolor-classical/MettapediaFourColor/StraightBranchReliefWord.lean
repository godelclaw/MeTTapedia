import MettapediaFourColor.StraightBranchReliefFive

/-!
# The two possible overflows below degree ten
-/
namespace FourColor.Augment.Local.Straight.Surround.Hinge.Branch
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open ExceptionalCoreOrientation ExceptionalCoreCollision ExceptionalOverlap
open Port.Wheel.Parallel Port.Dual Port.Dual.Moment Port.Wheel.Parallel.Junction
open Plate EndCount LeafPay
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
attribute [local instance] Classical.propDecidable

variable {W : Type} {G : SimpleGraph W} [G.LocallyFinite] {R : Data G}
  (geo : WheelGeometricDomain.Data R) {p a b c d h g x y z u v t q w e i j k l : W}

namespace Relief
open Wide Port.Height.Flood

/-- A non-pentagon can receive a transfer only between two fives.
At eight, neither flank may begin three consecutive fives. -/
def allow (b : Fin 8 → Bool) : Bool :=
  b 1 && b 7 && !(b 2 && b 3) && !(b 6 && b 5)

def eighth (b : Fin 8 → Bool) : ℤ :=
  if b 0 then price true (b 7) (b 1) else if allow b then 1 else 0

def ninth (b : Fin 9 → Bool) : ℤ :=
  if b 0 then price true (b 8) (b 1) else 1

def sumAt {n : ℕ} [NeZero n] (f : (Fin n → Bool) → ℤ) (b : Fin n → Bool) :=
  ∑ j, f (fun i => b (i+j))

def obstruction (b : Fin 8 → Bool) : Prop :=
  (b 0 = true ∧ b 1 = true ∧ b 2 = true ∧ b 3 = true ∧ b 4 = true) ∨
  (b 0 = true ∧ b 1 = true ∧ b 2 = true ∧ b 4 = true ∧ b 5 = true ∧ b 6 = true) ∨
  pattern b

instance (b : Fin 8 → Bool) : Decidable (obstruction b) := by
  unfold obstruction
  infer_instance

set_option maxHeartbeats 4500000 in
-- Count the four, three and five unit receipts and eligible incoming gaps.
theorem classify (b : Fin 8 → Bool) (ex : 20 < sumAt eighth b) :
    ∃ j, obstruction (fun i => b (i+j)) := by
  have check : ∀ a b c d e f g h : Bool,
      20 < sumAt eighth ![a,b,c,d,e,f,g,h] →
      ∃ j, obstruction (fun i => (![a,b,c,d,e,f,g,h] : Fin 8 → Bool) (i+j)) := by
    decide +kernel
  have eq : ![b 0, b 1, b 2, b 3, b 4, b 5, b 6, b 7] = b := by funext i; fin_cases i <;> rfl
  have r := check (b 0) (b 1) (b 2) (b 3) (b 4) (b 5) (b 6) (b 7)
  rw [eq] at r
  exact r ex

theorem limit (b : Fin 8 → Bool) (pat : pattern b) : sumAt eighth b = 22 := by
  obtain ⟨a,c,d,e,f,g,h,j⟩ := pat
  have eq : b = ![true,true,true,true,false,true,true,false] := by
    funext i; fin_cases i <;> assumption
  rw [eq]
  decide +kernel

set_option maxHeartbeats 5000000 in
-- The generous allowance of one per non-five works at nine.
theorem classify_nine (b : Fin 9 → Bool) (ex : 30 < sumAt ninth b) :
    ∃ j, let v := fun i => b (i+j)
         v 0 = true ∧ v 1 = true ∧ v 2 = true ∧
         v 3 = true ∧ v 4 = true ∧ v 5 = true := by
  let run (b : Fin 9 → Bool) :=
    b 0 = true ∧ b 1 = true ∧ b 2 = true ∧ b 3 = true ∧ b 4 = true ∧ b 5 = true
  let _ : ∀ b, Decidable (run b) := by intro b; unfold run; infer_instance
  have check : ∀ a b c d e f g h i : Bool,
      30 < sumAt ninth ![a,b,c,d,e,f,g,h,i] →
      ∃ j, run (fun t => (![a,b,c,d,e,f,g,h,i] : Fin 9 → Bool) (t+j)) := by
    unfold run
    decide +kernel
  have eq : ![b 0, b 1, b 2, b 3, b 4, b 5, b 6, b 7, b 8] = b := by
    funext i; fin_cases i <;> rfl
  have r := check (b 0) (b 1) (b 2) (b 3) (b 4) (b 5) (b 6) (b 7) (b 8)
  rw [eq] at r
  exact r ex

end Relief

end
end FourColor.Augment.Local.Straight.Surround.Hinge.Branch
