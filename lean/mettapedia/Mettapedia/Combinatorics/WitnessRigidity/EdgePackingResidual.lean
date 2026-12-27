import Mettapedia.Combinatorics.WitnessRigidity.EdgePackingRectangle

/-!
# Two unused letters give distinct factors for each sparse row
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.EdgePacking
open Matrix Finset

open Equiv
variable {K I L V : Type*} [Field K]
variable (P : Layout I L V) (X : V → V → K)
variable [Fintype L] [DecidableEq L]

def Regular := (∀ a b, X a b ≠ 0) ∧
  ∀ a b c d, a ≠ b → c ≠ d → X a d * X b c ≠ X a c * X b d

theorem swap_cost {x y : L} (ne : x ≠ y) (r c : L → V)
    (hr : Function.Injective r) (hc : Function.Injective c) (h : Regular X) :
    (∏ i, X (r i) (c (swap x y i))) ≠ ∏ i, X (r i) (c i) := by
  let s := (univ.erase x).erase y
  have split (f : L → K) : (∏ i, f i) = f x * f y * ∏ i ∈ s, f i := by
    rw [← mul_prod_erase _ _ (mem_univ x),
      ← mul_prod_erase _ _ (show y ∈ univ.erase x by simp [ne.symm]),mul_assoc]
  have rest : (∏ i ∈ s, X (r i) (c (swap x y i))) = ∏ i ∈ s, X (r i) (c i) := by
    refine prod_congr rfl (fun i hi => ?_)
    obtain ⟨ny,m⟩ := mem_erase.mp hi
    rw [swap_apply_of_ne_of_ne (mem_erase.mp m).1 ny]
  rw [split,split (fun i => X (r i) (c i)),swap_apply_left,swap_apply_right,rest]
  exact fun e => h.2 _ _ _ _ (hr.ne ne) (hc.ne ne)
    (mul_right_cancel₀ (prod_ne_zero_iff.mpr (fun _ _ => h.1 _ _)) e)

namespace Layout

def residual (j : I → Tri) (t : Bool) :=
  ∏ l, X (P.src j (.inr l)) (P.dst j (.inr (P.extra t l)))

theorem residual_ne (h : Regular X) (j : I → Tri) : P.residual X j false ≠ 0 :=
  prod_ne_zero_iff.mpr (fun _ _ => h.1 _ _)

theorem residual_diff (h : Regular X) (j : I → Tri) :
    P.residual X j true ≠ P.residual X j false := by
  simpa only [residual,extra,↓reduceIte,Bool.false_eq_true,Perm.one_apply] using
    swap_cost X P.ne (fun i => P.src j (.inr i)) (fun i => P.dst j (.inr i))
      ((P.src j).injective.comp Sum.inr_injective)
      ((P.dst j).injective.comp Sum.inr_injective) h

end Layout

end Mettapedia.Combinatorics.WitnessRigidity.EdgePacking
