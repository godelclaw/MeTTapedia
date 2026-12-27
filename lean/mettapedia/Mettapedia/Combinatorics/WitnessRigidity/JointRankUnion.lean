import Mettapedia.Combinatorics.WitnessRigidity.JointRankBound

/-!
# Counting only combinations of states which may succeed together
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.JointRank
open Matrix Finset
open scoped Classical

variable {I K : Type*} [Field K] [Fintype I] [DecidableEq I]

/-- All subsets of simultaneously nonzero tests are recorded. -/
def Allowed (F : Finset (Finset I)) (v : I → K) :=
  ∀ s : Finset I, (∀ i ∈ s, v i ≠ 0) → s ∈ F

def Downward (F : Finset (Finset I)) :=
  ∀ s ∈ F, ∀ t, t ⊆ s → t ∈ F

def sign (K : Type*) [Field K] (s : Finset I) : K :=
  (if s = ∅ then 1 else 0) - (-1)^s.card

def weight (F : Finset (Finset I)) (r : I → ℕ) :=
  ∑ s ∈ F, if s = ∅ then 0 else ∏ i ∈ s, r i

omit [Fintype I] in
theorem sign_volume (K : Type*) [Field K] (F : Finset (Finset I)) (r : I → ℕ) :
    volume F (sign K) r = weight F r := by
  unfold volume weight
  rw [← sum_coe_sort F (fun s => if s = ∅ then 0 else ∏ i ∈ s, r i)]
  refine sum_congr rfl fun s _ => ?_
  by_cases e : s.val = ∅
  · simp [sign,e]
  · simp [sign,e]

theorem union_all (v : I → K) :
    observe (univ : Finset I).powerset (sign K) v = 1 - ∏ i, (1 + -v i) := by
  unfold observe
  rw [sum_coe_sort _ (fun s => sign K s * ∏ i ∈ s, v i),prod_one_add]
  simp only [sign,sub_mul,ite_mul,one_mul,zero_mul,prod_neg,sum_sub_distrib,
    sum_ite_eq',mem_powerset,empty_subset,ite_true,prod_empty]

theorem union {F : Finset (Finset I)} {v : I → K} (h : Allowed F v) :
    observe F (sign K) v = 1 - ∏ i, (1 + -v i) := by
  rw [← union_all]
  unfold observe
  rw [sum_coe_sort _ (fun s => sign K s * ∏ i ∈ s, v i),
    sum_coe_sort _ (fun s => sign K s * ∏ i ∈ s, v i)]
  apply sum_subset (fun s _ => mem_powerset.mpr (subset_univ _))
  intro s _ n
  exact mul_eq_zero_of_right _ (by_contra fun nz => n (h s (prod_ne_zero_iff.mp nz)))

theorem exists_test {F : Finset (Finset I)} {v : I → K} (h : Allowed F v)
    (binary : ∀ i, v i = 0 ∨ v i = 1) :
    observe F (sign K) v = if ∃ i, v i = 1 then 1 else 0 := by
  rw [union h]
  split
  next e =>
    obtain ⟨i,hi⟩ := e
    rw [prod_eq_zero (mem_univ i) (by simp [hi]),sub_zero]
  next e =>
    push Not at e
    simp [fun i => (binary i).resolve_right (e i)]

end Mettapedia.Combinatorics.WitnessRigidity.JointRank
