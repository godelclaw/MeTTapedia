import MettapediaFourColor.StraightBranchWideCost

/-!
# The exceptional cyclic binary words of lengths eight and nine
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

namespace Wide

def coarse {n : ℕ} [NeZero n] (b : Fin n → Bool) :=
  ∑ i, ceilingAt (b (i-1)) (b i) (b (i+1))

def eight (b : Fin 8 → Bool) : Prop :=
  (b 0 = true ∧ b 1 = true ∧ b 2 = true ∧ b 3 = true ∧ b 4 = true) ∨
  (b 0 = true ∧ b 1 = true ∧ b 2 = true ∧ b 3 = true ∧ b 4 = false ∧
    b 5 = true ∧ b 6 = true ∧ b 7 = false) ∨
  (b 0 = true ∧ b 1 = true ∧ b 2 = true ∧ b 3 = false ∧ b 4 = true ∧
    b 5 = true ∧ b 6 = true ∧ b 7 = false) ∨
  (b 0 = true ∧ b 1 = true ∧ b 2 = true ∧ b 3 = false ∧ b 4 = true ∧
    b 5 = false ∧ b 6 = true ∧ b 7 = false) ∨
  (b 0 = true ∧ b 1 = true ∧ b 2 = false ∧ b 3 = true ∧ b 4 = true ∧
    b 5 = false ∧ b 6 = true ∧ b 7 = false) ∨
  (b 0 = true ∧ b 1 = false ∧ b 2 = true ∧ b 3 = false ∧ b 4 = true ∧
    b 5 = false ∧ b 6 = true ∧ b 7 = false)

instance (b : Fin 8 → Bool) : Decidable (eight b) := by
  unfold eight
  infer_instance

set_option maxHeartbeats 3200000 in
-- Count possible overflows using only the locations of fives.
theorem classify8 (b : Fin 8 → Bool) (big : 20 < coarse b) :
    ∃ j, eight (fun i => b (i+j)) := by
  have check : ∀ a b c d e f g h : Bool,
      20 < coarse ![a, b, c, d, e, f, g, h] →
      ∃ j, eight (fun i => (![a, b, c, d, e, f, g, h] : Fin 8 → Bool) (i+j)) := by
    decide +kernel
  have eq : ![b 0, b 1, b 2, b 3, b 4, b 5, b 6, b 7] = b := by funext i; fin_cases i <;> rfl
  have t := check (b 0) (b 1) (b 2) (b 3) (b 4) (b 5) (b 6) (b 7)
  rw [eq] at t
  exact t big

theorem sum8 (v : Fin 8 → ℤ) :
    ∑ i, v i = v 0 + v 1 + v 2 + v 3 + v 4 + v 5 + v 6 + v 7 := by
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ,
    Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_one]
  simp only [add_assoc]
  rfl

def nine (b : Fin 9 → Bool) : Prop :=
  (b 0 = true ∧ b 1 = true ∧ b 2 = true ∧ b 3 = true ∧ b 4 = true ∧
    b 5 = true) ∨
  (b 0 = true ∧ b 1 = true ∧ b 2 = true ∧ b 3 = true ∧ b 4 = true ∧
    b 5 = false ∧ b 6 = true ∧ b 7 = true ∧ b 8 = false) ∨
  (b 0 = true ∧ b 1 = true ∧ b 2 = true ∧ b 3 = true ∧ b 4 = false ∧
    b 5 = true ∧ b 6 = true ∧ b 7 = true ∧ b 8 = false)

instance (b : Fin 9 → Bool) : Decidable (nine b) := by
  unfold nine
  infer_instance

set_option maxHeartbeats 3200000 in
-- Count possible overflows using only the locations of fives.
theorem classify9 (b : Fin 9 → Bool) (big : 30 < coarse b) :
    ∃ j, nine (fun i => b (i+j)) := by
  have check : ∀ a b c d e f g h k : Bool,
      30 < coarse ![a, b, c, d, e, f, g, h, k] →
      ∃ j, nine (fun i => (![a, b, c, d, e, f, g, h, k] : Fin 9 → Bool) (i+j)) := by
    decide +kernel
  have eq : ![b 0, b 1, b 2, b 3, b 4, b 5, b 6, b 7, b 8] = b := by funext i; fin_cases i <;> rfl
  have t := check (b 0) (b 1) (b 2) (b 3) (b 4) (b 5) (b 6) (b 7) (b 8)
  rw [eq] at t
  exact t big

theorem sum9 (v : Fin 9 → ℤ) :
    ∑ i, v i = v 0 + v 1 + v 2 + v 3 + v 4 + v 5 + v 6 + v 7 + v 8 := by
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ,
    Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_one]
  simp only [add_assoc]
  rfl

end Wide

end
end FourColor.Augment.Local.Straight.Surround.Hinge.Branch
