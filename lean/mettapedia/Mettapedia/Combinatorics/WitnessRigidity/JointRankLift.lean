import Mettapedia.Combinatorics.WitnessRigidity.JointRankIncidence

/-!
# Exact rank of a multilinear observation with independently suppressible tests
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.JointRank
open Matrix Finset
open scoped Classical

variable {I K : Type*} [Field K] {A B : I → Type*}
  [Fintype I] [DecidableEq I] [∀ i, Fintype (A i)] [∀ i, Fintype (B i)]

variable (F : Finset (Finset I)) (a : Finset I → K) (M : ∀ i, Matrix (A i) (B i) K)

/-- A family of interactions with scalar coefficients. -/
def observe (v : I → K) : K := ∑ s : ↥F, a s.val * ∏ i ∈ s.val, v i

/-- A contribution for each interaction visible over the chosen field. -/
noncomputable def volume (r : I → ℕ) : ℕ :=
  ∑ s : ↥F, if a s.val = 0 then 0 else ∏ i ∈ s.val, r i

abbrev Panel (A : I → Type*) (F : Finset (Finset I)) := (∀ i, A i) × ↥F

def localValue (x : Panel A F) (y : Panel B F) (i : I) : K :=
  if i ∈ x.2.val ∧ i ∈ y.2.val then M i (x.1 i) (y.1 i) else 0

def lift : Matrix (Panel A F) (Panel B F) K :=
  Matrix.of fun x y => observe F a (localValue F M x y)

omit [Fintype I] [∀ i, Fintype (A i)] [∀ i, Fintype (B i)] in
theorem product (s : Finset I) (x : Panel A F) (y : Panel B F) :
    (∏ i ∈ s, localValue F M x y i) =
      if s ⊆ x.2.val ∧ s ⊆ y.2.val then word M s x.1 y.1 else 0 := by
  split
  next h =>
    refine prod_congr rfl fun i hi => ?_
    exact ite_eq_left ⟨h.1 hi,h.2 hi⟩
  next h =>
    obtain ⟨i,hi,miss⟩ : ∃ i ∈ s, ¬(i ∈ x.2.val ∧ i ∈ y.2.val) := by
      by_contra! e
      exact h ⟨fun _ hi => (e _ hi).1,fun _ hi => (e _ hi).2⟩
    exact prod_eq_zero hi (ite_eq_right miss)

omit [Fintype I] [∀ i, Fintype (A i)] [∀ i, Fintype (B i)] in
theorem factor :
    lift F a M = together F (fun s => a s.val • word M s.val) := by
  ext x y
  simp only [lift,of_apply,observe,product,together,Matrix.smul_apply,smul_eq_mul,mul_ite,mul_zero]

theorem exact_rank [∀ i, Nonempty (A i)] [∀ i, Nonempty (B i)] :
    (lift F a M).rank = volume F a (fun i => (M i).rank) := by
  rw [factor,rank_together]
  apply Finset.sum_congr rfl
  intro s _
  split
  next e => simp [e]
  next e => rw [rank_smul_of_mem_nonZeroDivisors _ (mem_nonZeroDivisors_of_ne_zero e),word_rank]

end Mettapedia.Combinatorics.WitnessRigidity.JointRank
