import MettapediaFourColor.StraightBranchAxisView

/-!
# The possible run lengths on crowded rims, up to rotation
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

namespace Axis
open Port.Height.Flood

def amount {n : ℕ} (b : Fin n → Bool) : ℤ := ∑ i, if b i then 1 else 0

theorem amount_eq {n : ℕ} [NeZero n] {r : Fin n → W} (row : RimAt R h r) :
    amount (Relief.bits G r) = ((atFives G h).card : ℤ) := by
  have e := Relief.around row (fun p => if G.degree p = 5 then 1 else 0)
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one] at e
  simpa [amount, Relief.bits, atFives] using e.symm

def layout7 (b : Fin 7 → Bool) : Prop :=
  (b 0 = true ∧ b 1 = true ∧ b 2 = true ∧ b 3 = true) ∨
  (b 0 = true ∧ b 1 = true ∧ b 2 = true ∧ b 3 = false ∧
      b 4 = true ∧ b 5 = true ∧ b 6 = false) ∨
  (b 0 = true ∧ b 1 = true ∧ b 2 = true ∧ b 3 = false ∧
      b 4 = true ∧ b 5 = false ∧ b 6 = false) ∨
  (b 0 = true ∧ b 1 = true ∧ b 2 = true ∧ b 3 = false ∧
      b 4 = false ∧ b 5 = true ∧ b 6 = false) ∨
  (b 0 = true ∧ b 1 = true ∧ b 2 = false ∧ b 3 = true ∧
      b 4 = true ∧ b 5 = false ∧ b 6 = false) ∨
  (b 0 = true ∧ b 1 = false ∧ b 2 = true ∧ b 3 = false ∧
      b 4 = true ∧ b 5 = true ∧ b 6 = false) ∨
  (b 0 = true ∧ b 1 = true ∧ b 2 = true ∧ b 3 = false ∧
      b 4 = false ∧ b 5 = false ∧ b 6 = false) ∨
  (b 0 = true ∧ b 1 = true ∧ b 2 = false ∧ b 3 = true ∧
      b 4 = false ∧ b 5 = false ∧ b 6 = false) ∨
  (b 0 = true ∧ b 1 = true ∧ b 2 = false ∧ b 3 = false ∧
      b 4 = true ∧ b 5 = false ∧ b 6 = false) ∨
  (b 0 = true ∧ b 1 = true ∧ b 2 = false ∧ b 3 = false ∧
      b 4 = false ∧ b 5 = true ∧ b 6 = false) ∨
  (b 0 = true ∧ b 1 = false ∧ b 2 = true ∧ b 3 = false ∧
      b 4 = true ∧ b 5 = false ∧ b 6 = false)

instance (b : Fin 7 → Bool) : Decidable (layout7 b) := by
  unfold layout7
  infer_instance

-- The mask classifies only which spokes are pentagons.
theorem turn7 (b : Fin 7 → Bool) (big : 2 < amount b) :
    ∃ j, layout7 (fun i => b (i+j)) := by
  have check : ∀ a b c d e f g : Bool,
      2 < amount ![a, b, c, d, e, f, g] →
      ∃ j, layout7 (fun i => (![a, b, c, d, e, f, g] : Fin 7 → Bool) (i+j)) := by
    decide +kernel
  have eq : ![b 0, b 1, b 2, b 3, b 4, b 5, b 6] = b := by funext i; fin_cases i <;> rfl
  have test := check (b 0) (b 1) (b 2) (b 3) (b 4) (b 5) (b 6)
  rw [eq] at test
  exact test big


def layout8 (b : Fin 8 → Bool) : Prop :=
  (b 0 = true ∧ b 1 = true ∧ b 2 = true ∧ b 3 = true ∧
      b 4 = true) ∨
  (b 0 = true ∧ b 1 = true ∧ b 2 = true ∧ b 3 = false ∧
      b 4 = true ∧ b 5 = true ∧ b 6 = true) ∨
  (b 0 = true ∧ b 1 = true ∧ b 2 = true ∧ b 3 = true ∧
      b 4 = false ∧ b 5 = true ∧ b 6 = true ∧ b 7 = false) ∨
  (b 0 = true ∧ b 1 = true ∧ b 2 = true ∧ b 3 = true ∧
      b 4 = false ∧ b 5 = true ∧ b 6 = false ∧ b 7 = false) ∨
  (b 0 = true ∧ b 1 = true ∧ b 2 = true ∧ b 3 = true ∧
      b 4 = false ∧ b 5 = false ∧ b 6 = true ∧ b 7 = false) ∨
  (b 0 = true ∧ b 1 = true ∧ b 2 = true ∧ b 3 = false ∧
      b 4 = true ∧ b 5 = true ∧ b 6 = false ∧ b 7 = false) ∨
  (b 0 = true ∧ b 1 = true ∧ b 2 = true ∧ b 3 = false ∧
      b 4 = false ∧ b 5 = true ∧ b 6 = true ∧ b 7 = false) ∨
  (b 0 = true ∧ b 1 = true ∧ b 2 = true ∧ b 3 = false ∧
      b 4 = true ∧ b 5 = false ∧ b 6 = true ∧ b 7 = false) ∨
  (b 0 = true ∧ b 1 = true ∧ b 2 = false ∧ b 3 = true ∧
      b 4 = true ∧ b 5 = false ∧ b 6 = true ∧ b 7 = false)

instance (b : Fin 8 → Bool) : Decidable (layout8 b) := by
  unfold layout8
  infer_instance

-- The mask classifies only which spokes are pentagons.
theorem turn8 (b : Fin 8 → Bool) (big : 4 < amount b) :
    ∃ j, layout8 (fun i => b (i+j)) := by
  have check : ∀ a b c d e f g h : Bool,
      4 < amount ![a, b, c, d, e, f, g, h] →
      ∃ j, layout8 (fun i => (![a, b, c, d, e, f, g, h] : Fin 8 → Bool) (i+j)) := by
    decide +kernel
  have eq : ![b 0, b 1, b 2, b 3, b 4, b 5, b 6, b 7] = b := by funext i; fin_cases i <;> rfl
  have test := check (b 0) (b 1) (b 2) (b 3) (b 4) (b 5) (b 6) (b 7)
  rw [eq] at test
  exact test big


def layout9 (b : Fin 9 → Bool) : Prop :=
  (b 0 = true ∧ b 1 = true ∧ b 2 = true ∧ b 3 = true ∧
      b 4 = true ∧ b 5 = true) ∨
  (b 0 = true ∧ b 1 = true ∧ b 2 = true ∧ b 3 = true ∧
      b 4 = false ∧ b 5 = true ∧ b 6 = true ∧ b 7 = true) ∨
  (b 0 = true ∧ b 1 = true ∧ b 2 = true ∧ b 3 = true ∧
      b 4 = true ∧ b 5 = false ∧ b 6 = true ∧ b 7 = true ∧
      b 8 = false)

instance (b : Fin 9 → Bool) : Decidable (layout9 b) := by
  unfold layout9
  infer_instance

-- The mask classifies only which spokes are pentagons.
theorem turn9 (b : Fin 9 → Bool) (big : 6 < amount b) :
    ∃ j, layout9 (fun i => b (i+j)) := by
  have check : ∀ a b c d e f g h k : Bool,
      6 < amount ![a, b, c, d, e, f, g, h, k] →
      ∃ j, layout9 (fun i => (![a, b, c, d, e, f, g, h, k] : Fin 9 → Bool) (i+j)) := by
    decide +kernel
  have eq : ![b 0, b 1, b 2, b 3, b 4, b 5, b 6, b 7, b 8] = b := by funext i; fin_cases i <;> rfl
  have test := check (b 0) (b 1) (b 2) (b 3) (b 4) (b 5) (b 6) (b 7) (b 8)
  rw [eq] at test
  exact test big

end Axis

end
end FourColor.Augment.Local.Straight.Surround.Hinge.Branch
