import Mettapedia.Combinatorics.WitnessRigidity.ProbeRecovery

/-!
# Perturbations concentrated in a single coefficient

A monomial has a transparent effect on the oracle transcript.
Counting its nonzeros reduces to counting free coordinates.
-/

open Finset
namespace Mettapedia.Combinatorics.WitnessRigidity

namespace LocalMoments

variable {ι K : Type*} [Fintype ι] [DecidableEq ι] [Field K]
  {f g h u v : Finset ι → K} {Y y x z S T : Finset ι} {i : ι} {k m n : ℕ}

omit [Fintype ι] [DecidableEq ι] in
theorem coefficient_add (f g : Finset ι → K) (S : Finset ι) :
    coefficient (f+g) S = coefficient f S + coefficient g S := by
  simp only [coefficient,Pi.add_apply,mul_add,sum_add_distrib]

omit [Fintype ι] [DecidableEq ι] in
theorem coefficient_sub (f g : Finset ι → K) (S : Finset ι) :
    coefficient (f-g) S = coefficient f S - coefficient g S := by
  simp only [coefficient,Pi.sub_apply,mul_sub,sum_sub_distrib]

theorem coefficient_monomial (K : Type*) [Field K] (S T : Finset ι) :
    coefficient (monomial K S) T = if S = T then 1 else 0 := by
  unfold coefficient
  split_ifs with same
  · subst S
    rw [sum_eq_single_of_mem T (mem_powerset.mpr (Subset.refl _))]
    · simp [monomial,← mul_pow]
    intro x hx ne
    have ns : ¬T ⊆ x := fun h => ne (Subset.antisymm (mem_powerset.mp hx) h)
    simp [monomial,ns]
  by_cases sub : S ⊆ T
  · have lt := card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨sub,same⟩)
    rw [(monomial_cost K S).degree T lt,mul_zero]
  rw [sum_eq_zero,mul_zero]
  intro x hx
  have ns : ¬S ⊆ x := fun h => sub (h.trans (mem_powerset.mp hx))
  simp [monomial,ns]

theorem monomial_weight (K : Type*) [Field K] [DecidableEq K] (S : Finset ι) :
    weight (monomial K S) = 2^Sᶜ.card := by
  rw [← card_powerset]
  have ok (x : Finset ι) : x ∈ hits (monomial K S) ↔ S ⊆ x := by
    simp [mem_hits,monomial]
  change (hits (monomial K S)).card = _
  refine card_bij' (fun x _ => xᶜ) (fun x _ => xᶜ) ?_ ?_ ?_ ?_
  · intro x hx
    exact mem_powerset.mpr (compl_le_compl (ok x |>.mp hx))
  · intro x hx
    apply (ok _).mpr
    simpa using compl_le_compl (mem_powerset.mp hx)
  · exact fun _ _ => compl_compl _
  exact fun _ _ => compl_compl _

theorem overlap (S T : Finset ι) :
    (S ∪ T)ᶜ.card + (T \ S).card = Sᶜ.card := by
  have := card_sdiff_add_card T S
  rw [union_comm] at this
  have := card_le_univ (S ∪ T)
  rw [card_compl,card_compl]
  omega

theorem volume (S T : Finset ι) :
    2^(S ∪ T)ᶜ.card * 2^(T \ S).card = 2^Sᶜ.card := by rw [← pow_add,overlap]

end LocalMoments

end Mettapedia.Combinatorics.WitnessRigidity
