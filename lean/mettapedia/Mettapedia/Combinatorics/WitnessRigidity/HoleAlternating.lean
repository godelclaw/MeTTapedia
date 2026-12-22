import Mettapedia.Combinatorics.WitnessRigidity.LocusVolume

/-!
# Alternating sums on the ternary sign cube
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.Hole
open scoped Classical
open Finset Module Locus
variable {I : Type*} [Fintype I] [DecidableEq I]

def parity (x : Cube I) : F := ∏ i, sign x i

omit [DecidableEq I] in
theorem parity_ne (x : Cube I) : parity x ≠ 0 := by
  apply prod_ne_zero_iff.mpr
  intro i _
  cases e : x i <;> simp [sign,e]

theorem cancel_term (t : Index (Bit I)) (small : weight t < Fintype.card I) :
    ∑ x : Cube I, parity x * term sign t x = 0 := by
  obtain ⟨i,hi⟩ : ∃ i, (t i).val = 0 := by
    by_contra! h
    have le : ∑ _ : I, 1 ≤ weight t := sum_le_sum (fun i _ => Nat.one_le_iff_ne_zero.mpr (h i))
    simp at le
    omega
  let f (i : I) (a : Bool) := (if a then (1:F) else -1) *
    (if a then (1:F) else -1) ^ (t i).val
  have e (x : Cube I) : parity x * term sign t x = ∏ i, f i (x i) := by
    rw [parity,term,← prod_mul_distrib]
    rfl
  simp_rw [e]
  rw [← Fintype.prod_sum f]
  exact prod_eq_zero (mem_univ i) (by simp [f,hi])

theorem cancel {d : ℕ} (small : d < Fintype.card I) {f : Cube I → F}
    (h : f ∈ space sign (Bit I) d) : ∑ x, parity x * f x = 0 := by
  let : DecidableEq (Cube I → F) := Classical.typeDecidableEq _
  induction h using Submodule.span_induction with
  | mem u hu =>
    obtain ⟨t,a,rfl⟩ := mem_image.mp hu
    exact cancel_term t (lt_of_le_of_lt (mem_filter.mp a).2 small)
  | zero => simp
  | add u v _ _ a b => simp only [Pi.add_apply,mul_add,sum_add_distrib,a,b,add_zero]
  | smul c u _ r =>
    simp only [Pi.smul_apply,smul_eq_mul,mul_left_comm (parity _) c,← mul_sum,r,mul_zero]

end Mettapedia.Combinatorics.WitnessRigidity.Hole
