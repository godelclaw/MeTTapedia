import Mettapedia.Combinatorics.WitnessRigidity.MenuSumBlocks

/-!
# Exact rank formula for queries with a single common budget
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.MenuSum
open Finset Priced JointRank
open scoped Classical

variable {I P : Type*} [Fintype I] [DecidableEq I] [Preorder P] {A B : I → Type*}
  [∀ i, Fintype (A i)] (R : ∀ i, A i → B i → Prop)
  (p : ∀ i, A i → B i → P) {F : Finset (Finset I)}

omit [Fintype I] [∀ i, Fintype (A i)] in
theorem piece (K : Type*) [Field K] (x : Panel A F) (z : Columns B P F) (s : Finset I) :
    (∏ i ∈ s, table K (common R p F i) x z) =
    if s ⊆ x.2.val ∧ s ⊆ z.2.val then interaction R p K s x.1 z.1 else 0 := by
  split
  next h =>
    rw [← indicator_product]
    refine prod_congr rfl fun i hi => ?_
    simp only [table,common,Matrix.of_apply,h.1 hi,h.2 hi,true_and]
  next h =>
    obtain ⟨i,hi,miss⟩ : ∃ i ∈ s, ¬ (i ∈ x.2.val ∧ i ∈ z.2.val) := by
      by_contra! e
      exact h ⟨fun _ hi => (e _ hi).1,fun _ hi => (e _ hi).2⟩
    exact prod_eq_zero hi (by simp [common,table,miss])

omit [∀ i, Fintype (A i)] in
theorem decompose (K : Type*) [Field K] (down : Downward F) :
    table K (accepts (common R p F)) =
      together F (fun s => sign K s.val • interaction R p K s.val) := by
  rw [indicator K (available R p down)]
  ext x z
  simp only [combine,Matrix.of_apply,observe,piece,together,Matrix.smul_apply,smul_eq_mul,
    mul_ite,mul_zero]

theorem stack (K : Type*) [Field K] [Fintype P] [∀ i, Fintype (B i)] (down : Downward F) :
    (table K (feasible R p F)).rank =
      ∑ s ∈ F, if s = ∅ then 0 else (interaction R p K s).rank := by
  have eq := Matrix.rank_submatrix (table K (feasible R p F)) (Equiv.refl _) reorder
  rw [← eq,show ⇑(Equiv.refl (Panel A F)) = id from rfl,permute,decompose R p K down,
    rank_together,← sum_coe_sort F (fun s => if s = ∅ then 0 else (interaction R p K s).rank)]
  refine sum_congr rfl fun s _ => ?_
  by_cases h : s.val = ∅
  · simp [sign,h]
  have nz : sign K s.val ≠ 0 := by simp [sign,h]
  rw [Matrix.rank_smul_of_mem_nonZeroDivisors _ (mem_nonZeroDivisors_of_ne_zero nz),
    ite_eq_right h]

end Mettapedia.Combinatorics.WitnessRigidity.MenuSum
