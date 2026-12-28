import MettapediaFourColor.StraightPoleCentreFractional

/-!
# Signed weights with repeated centres
-/
namespace FourColor.Augment.Local.Straight.Surround
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open ExceptionalCoreOrientation ExceptionalOverlap EvenWheelBoundaryReading
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
variable {W : Type} {G : SimpleGraph W} [G.LocallyFinite] {R : Data G}
  {x y : W}

variable [Fintype W] (geo : WheelGeometricDomain.Data R) {v w p q r : W}

open Port.Height.Flood

attribute [local instance] Classical.propDecidable

variable {a b z t : W}

variable {c u : W}


open Port.Wheel Parallel Ternary

namespace Centre
def meets (G : SimpleGraph W) (s : Finset W) (r : Option W) (x : W) : Prop :=
  match r with
  | none => x ∈ s
  | some a => a = x ∨ G.Adj a x

def debit (G : SimpleGraph W) [G.LocallyFinite] (s : Finset W) (r : Option W) (x : W) : ℤ :=
  match r with
  | none => if x ∈ s then bill G x else 0
  | some a => account G a x

omit [Fintype W] in
theorem debit_hit (s : Finset W) (r : Option W) (x : W) :
    (if meets G s r x then worth G x else 0) ≤ debit G s r x := by
  cases r with
  | none =>
    simp only [meets, debit]
    split <;> first | exact worth_le x | exact le_rfl
  | some a =>
    simp only [meets, debit]
    split
    · exact covered ‹_›
    next miss => exact off_account (fun e => miss (.inl e))

omit [Fintype W] in
theorem debit_anchor (s : Finset W) (r : Option W) (x : W) :
    (if r = some x then worth G x else 0) ≤ debit G s r x := by
  cases r with
  | none =>
    simp only [debit, reduceCtorEq, ↓reduceIte]
    split <;> first | exact nonneg_bill x | exact le_rfl
  | some a =>
    simp only [debit, Option.some.injEq]
    split
    · exact covered (.inl ‹_›)
    exact off_account ‹_›

variable {I : Type} {n : ℕ} (s : I → Finset W) (rows : I → Option W) (T : Finset I)

theorem signed_column (x : W)
    (all : ∀ y ∈ LargeFaces G, n ≤ (T.filter fun i => meets G (s i) (rows i) y).card)
    (few : (T.filter fun i => rows i = some x).card ≤ n) :
    (n : ℤ) * worth G x ≤ ∑ i ∈ T, debit G (s i) (rows i) x := by
  by_cases pos : 0 < worth G x
  · have hi : x ∈ LargeFaces G := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
      unfold worth at pos
      split at pos
      · assumption
      omega
    refine le_trans ?_ (Finset.sum_le_sum (s := T)
      (fun i _ => debit_hit (G := G) (s i) (rows i) x))
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast all x hi) pos.le
  refine le_trans ?_ (Finset.sum_le_sum (s := T)
    (fun i _ => debit_anchor (G := G) (s i) (rows i) x))
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonpos_right (by exact_mod_cast few) (le_of_not_gt pos)

end Centre

end
end FourColor.Augment.Local.Straight.Surround
