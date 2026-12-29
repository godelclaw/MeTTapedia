import Mettapedia.Combinatorics.WitnessRigidity.ServiceSequential

/-!
# Decomposing the cost of a sequential mask at any next site
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.Service
open Finset SpliceMasks
open scoped Classical BigOperators

noncomputable section


variable {I C Z : Type*} {M : (I → Z) → I → C} {S : Finset I} {a x y : I → Z}

theorem Sequential.change (h : Sequential M S a) {N : (I → Z) → I → C}
    (he : ∀ x, Outside S a x → ∀ i ∈ S, M x i = N x i) :
    Sequential N S a := by
  induction h with
  | done a => exact .done a
  | @step s i hi a c hc _ ih =>
    refine .step hi c (fun x hx => (he x hx i (mem_insert_self _ _)).symm.trans (hc x hx))
      (fun z => ih z ?_)
    exact fun x hx j hj => he x ((outside_update hi).mp hx).1 j (mem_insert_of_mem hj)

variable [Fintype I] [Fintype Z] {w : C → Z → ℚ}

theorem subbill_step {i : I} (hi : i ∉ S) {c : C}
    (hc : ∀ x, Outside (insert i S) a x → M x i = c) (k p : ℚ) :
    subbill w M k p (insert i S) a =
      ∑ z, subbill w M k (p * w c z) S (Function.update a i z) := by
  unfold subbill
  rw [← sum_fiberwise _ (fun x : I → Z => x i)]
  apply sum_congr rfl
  intro z _
  have hf : (univ.filter (Outside (insert i S) a)).filter (fun x => x i = z) =
      univ.filter (Outside S (Function.update a i z)) := by
    ext x
    simp [outside_update hi]
  rw [hf]
  apply sum_congr rfl
  intro x hx
  obtain ⟨hl,hr⟩ := (outside_update hi).mp (mem_filter.mp hx).2
  rw [prod_insert hi,hc _ hl,hr,mul_assoc]

theorem subbill_congr {N : (I → Z) → I → C}
    (he : ∀ x, Outside S a x → ∀ i ∈ S, M x i = N x i) (k p : ℚ) :
    subbill w M k p S a = subbill w N k p S a := by
  apply sum_congr rfl
  intro x hx
  have hh (j) (hj : j ∈ S) : w (M x j) (x j) = w (N x j) (x j) := by
    rw [he x (mem_filter.mp hx).2 j hj]
  rw [prod_congr rfl hh]

omit [Fintype I] in
theorem subbill_full {n : ℕ} (a : Fin n → Z) (M : (Fin n → Z) → Fin n → C) (k : ℚ) :
    subbill w M k 1 univ a = bill w M k := by
  simp only [subbill,bill,picked,excess,one_mul]
  congr 1
  ext x
  simp [Outside]

end

end Mettapedia.Combinatorics.WitnessRigidity.Service
