import Mettapedia.Combinatorics.WitnessRigidity.ProbeMonomials
import Mettapedia.Combinatorics.WitnessRigidity.Contraction

/-!
# Invisible perturbations of a minimum table

The first deletion and exchange grids leave the weight unchanged.
A double exchange increases the weight to three halves of minimum.
Each perturbation changes just one coefficient.
-/

open Finset
namespace Mettapedia.Combinatorics.WitnessRigidity

namespace LocalMoments

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  {f g h u v : Finset ι → F} {Y y x z S T : Finset ι} {i : ι} {k m n : ℕ}
variable {D : Finset ι} {a b : ℕ}

open Spin

def swapped (D T : Finset ι) := monomial F D - monomial F T

theorem swap_volume (D T : Finset ι) :
    weight (swapped D T) + 2 * 2^(D ∪ T)ᶜ.card = 2^Dᶜ.card + 2^Tᶜ.card := by
  rw [← monomial_weight F,← monomial_weight F,← monomial_weight F,
    ← present_sum,← present_sum,← present_sum,← present_sum,mul_sum,← sum_add_distrib,
    ← sum_add_distrib]
  apply sum_congr rfl
  intro x _
  by_cases u : D ⊆ x <;> by_cases v : T ⊆ x <;>
    simp [swapped,monomial,union_subset_iff,u,v,present]

theorem swap_weight (h : T ∈ grid D a b) :
    weight (swapped D T) + 2 * 2^(D ∪ T)ᶜ.card =
      2^(D ∪ T)ᶜ.card * 2^b + 2^(D ∪ T)ᶜ.card * 2^a := by
  obtain ⟨ha,hb⟩ := grid_mem.mp h
  rw [swap_volume,← ha,← hb,volume D T,union_comm,volume T D]

theorem base_weight (D : Finset ι) : 0 < 2^Dᶜ.card ∧ weight (monomial F D) = 2^Dᶜ.card :=
  ⟨by positivity,monomial_weight ..⟩

theorem single (h : T ∈ grid D 1 0 ∪ grid D 1 1) : weight (swapped D T) = 2^Dᶜ.card := by
  have v := volume D T
  rcases mem_union.mp h with l|l <;>
    have s := swap_weight l <;> rw [(grid_mem.mp l).2] at v <;> omega

theorem double (h : T ∈ grid D 2 2) : 2 * weight (swapped D T) = 3 * 2^Dᶜ.card := by
  have v := volume D T
  rw [(grid_mem.mp h).2] at v
  have := swap_weight h
  omega

theorem minimum_instance (D : Finset ι) : Instance D (monomial F D) := by
  have := base_weight D
  exact ⟨(monomial_cost F D).degree,by simp [coefficient_monomial],by omega⟩

theorem swapped_instance (h : T ∈ requested D)
    (w : 2 * weight (swapped D T) ≤ 3 * 2^Dᶜ.card) : Instance D (swapped D T) := by
  have s := requested_iff.mp h
  have := base_weight D
  refine ⟨((monomial_cost F D).sub ((monomial_cost F T).mono s.2.2.1)).degree,?_,by omega⟩
  simp [swapped,coefficient_sub,coefficient_monomial,s.1]

omit [Fintype ι] in
theorem missing (h : (D \ T).card = a) (pos : 0 < a) : ¬ D ⊆ T := by
  intro sub
  rw [sdiff_eq_empty_iff_subset.mpr sub,card_empty] at h
  omega

theorem swap_differs (h : T ∈ requested D) : models (monomial F D) ≠ models (swapped D T) := by
  have ns : ¬ D ⊆ T := by
    intro sub
    have := requested_iff.mp h
    exact this.1 (eq_of_subset_of_card_le sub this.2.2.1).symm
  intro he
  have hm : T ∈ models (swapped D T) := by
    exact mem_filter.mpr ⟨mem_univ _,by simp [swapped,monomial,ns]⟩
  rw [← he] at hm
  exact (mem_filter.mp hm).2 (by simp [monomial,ns])

theorem invisible (D : Finset ι) (ne : T ≠ S) :
    coefficient (swapped D T) S = coefficient (monomial F D) S := by
  simp [swapped,coefficient_sub,coefficient_monomial,ne]

end LocalMoments

end Mettapedia.Combinatorics.WitnessRigidity
