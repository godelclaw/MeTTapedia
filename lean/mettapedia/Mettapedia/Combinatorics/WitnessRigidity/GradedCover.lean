import Mettapedia.Combinatorics.WitnessRigidity.GradedStandard
import Mettapedia.Combinatorics.WitnessRigidity.AccessShearer

/-!
# Shearer's inequality for the associated graded observation algebra

If each reading occurs in at least r of the indicated families, the
r-th power of the joint rank is at most the product of their profiles.
To compute a profile, quotient at each level by all cheaper *global*
readings before counting the remaining local dimensions. This charges
one shortcut shared by many families wherever it removes a distinction.
-/

open Finset Module
namespace Mettapedia.Combinatorics.WitnessRigidity.Graded

open Access.Cover

variable {I X K B : Type*} [Field K] [Fintype I] [Fintype X]
  {c : (I →₀ ℕ) →+ ℕ} {a b : I →₀ ℕ} {r : ℕ}

omit [Fintype I] in
theorem cost_mono (c : (I →₀ ℕ) →+ ℕ) (le : a ≤ b) : c a ≤ c b := by
  have eq := congrArg c (add_tsub_cancel_of_le le)
  rw [map_add] at eq
  omega

section Ordered
variable [LinearOrder I]

noncomputable def project (A : Finset I) (a : I →₀ ℕ) := a.filter (· ∈ A)

omit [Fintype I] in
theorem project_le (A : Finset I) (a : I →₀ ℕ) : project A a ≤ a := by
  rw [Finsupp.le_def]
  intro i
  simp only [project,Finsupp.filter_apply]
  split <;> simp

omit [Fintype I] in
theorem project_read {A : Finset I} {i : I} (hi : i ∈ A)
    (h : project A a = project A b) : a i = b i := by
  simpa [project,Finsupp.filter_apply,hi] using DFunLike.congr_fun h i

theorem project_bound (v : I → X → K) (c : (I →₀ ℕ) →+ ℕ) (A : Finset I) (d : ℕ) :
    #((standard v c d).image (project A)) ≤ profile v c A d := by
  classical
  let S := (standard v c d).image (project A)
  have st (a) (ha : a ∈ S) : Standard v c a ∧ c a ≤ d ∧ a.support ⊆ A := by
    obtain ⟨b,hb,rfl⟩ := mem_image.mp ha
    obtain ⟨u,l⟩ := mem_standard.mp hb
    refine ⟨u.divisor (project_le A b),(cost_mono c (project_le A b)).trans l,?_⟩
    rw [project,Finsupp.support_filter]
    exact fun _ m => (mem_filter.mp m).2
  have eq : ∑ n ∈ range (d+1), #{a ∈ S | c a = n} = #S := by
    rw [sum_card_fiberwise_eq_card_filter,filter_true_of_mem]
    exact fun a ha => mem_range.mpr (Nat.lt_succ_of_le (st a ha).2.1)
  change #S ≤ _
  rw [← eq,profile]
  exact sum_le_sum fun n _ => level_count
    (fun a m => (st a (mem_filter.mp m).1).1)
    (fun a m => (st a (mem_filter.mp m).1).2.2)
    (fun _ m => (mem_filter.mp m).2)

end Ordered

variable [Fintype B] {A : B → Finset I}

/-- The cover is given as a lower bound on multiplicities. Repeated
families implement rational fractional covers by clearing denominators. -/
theorem cover (v : I → X → K) (c : (I →₀ ℕ) →+ ℕ) (d : ℕ)
    (pos : 0 < r) (many : ∀ i, ∃ T : Finset B, #T = r ∧ ∀ b ∈ T, i ∈ A b) :
    finrank K (space v c univ d) ^ r ≤ ∏ b, profile v c (A b) d := by
  let _ : LinearOrder I := LinearOrder.lift' (Fintype.equivFin I) (Fintype.equivFin I).injective
  classical
  have disc : Distinguishes (fun b => project (A b)) (standard v c d) r := by
    intro x _ y _ ne
    obtain ⟨i,hi⟩ : ∃ i, x i ≠ y i := by
      by_contra! h
      exact ne (Finsupp.ext h)
    obtain ⟨T,eq,m⟩ := many i
    refine ⟨fun z => decide (z i = x i),T,by simp [Ne.symm hi],eq,?_⟩
    intro b hb u _ w _ h
    simp only [project_read (m b hb) h]
  rw [standard_rank]
  exact (shearer pos disc).trans (prod_le_prod' fun _ _ => project_bound ..)

end Mettapedia.Combinatorics.WitnessRigidity.Graded
