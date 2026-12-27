import Mettapedia.Combinatorics.WitnessRigidity.IntegralSectionColumn

/-!
# How many atoms disagree everywhere with an anchor?
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.IntegralSection
open Finset SignedMarginal
open LocalDistribution (Agrees)
open scoped Classical

variable {V A : Type*} [Fintype V] [DecidableEq V] [Fintype A]
variable {s t : Finset V} {a b d : V → A} {w : (V → A) → ℤ}
variable {F : Visible V}

noncomputable section

variable {P Q : Operator V A} {D E : ℤ}

def Opposite (d a : V → A) := ∀ i, a i ≠ d i

omit [DecidableEq V] [Fintype A] in
theorem opp_iff (d a : V → A) : Opposite d a ↔ support d a = univ := by
  simp [Opposite,eq_univ_iff_forall,mem_support]

omit [DecidableEq V] [Fintype V] [Fintype A] in
theorem opp_comm (d a : V → A) : Opposite d a ↔ Opposite a d :=
  forall_congr' fun _ => ne_comm

def oppositeLetters (d : V → A) :
    {a : V → A // Opposite d a} ≃ ∀ i, {c : A // c ≠ d i} where
  toFun a i := ⟨a.val i,a.property i⟩
  invFun f := ⟨fun i => (f i).val,fun i => (f i).property⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem opp_count (d : V → A) :
    (univ.filter (Opposite d)).card = (Fintype.card A - 1) ^ Fintype.card V := by
  have nc (a : A) : Fintype.card {b : A // b ≠ a} = Fintype.card A - 1 := by
    rw [Fintype.card_subtype_compl (fun b => b = a)]
    simp
  rw [← Fintype.card_subtype,Fintype.card_congr (oppositeLetters d),Fintype.card_pi]
  simp [nc]

omit [DecidableEq V] [Fintype A] in
theorem visible_iff : boundary univ (support d a) ↔ ¬ Opposite d a := by
  rw [opp_iff,boundary,Finset.ssubset_iff_subset_ne]
  exact and_iff_right (subset_univ _)

theorem deficit_anchored (d a : V → A) :
    deficit 1 (anchored d (boundary univ)) a = if Opposite d a then 1 else 0 := by
  rw [deficit,diagonal (lower_boundary _)]
  by_cases h : Opposite d a <;> simp [visible_iff,h]

theorem total_anchored (d : V → A) :
    ∑ a, deficit 1 (anchored d (boundary univ)) a =
      (((Fintype.card A - 1) ^ Fintype.card V : ℕ) : ℤ) := by
  simp_rw [deficit_anchored]
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one,opp_count]

theorem Scaled.total (hp : Scaled (boundary univ) D P) (d : V → A) :
    ∑ a, deficit D P a =
      D * (((Fintype.card A - 1) ^ Fintype.card V : ℕ) : ℤ) := by
  rw [hp.sum_deficit (lower_boundary _) d,← total_anchored d,
    (scaled_anchored (lower_boundary _) d).sum_deficit (lower_boundary _) d,one_mul]

end

end Mettapedia.Combinatorics.WitnessRigidity.IntegralSection
