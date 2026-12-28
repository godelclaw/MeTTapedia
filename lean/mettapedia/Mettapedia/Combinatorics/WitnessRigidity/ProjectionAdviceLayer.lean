import Mettapedia.Combinatorics.WitnessRigidity.ProjectionAdviceScores

/-!
# Counting inputs with a prescribed number of positive queried bits
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.ProjectionAdvice
open Finset
open scoped Classical

variable {I A : Type*} [DecidableEq I] [Fintype I]

noncomputable section

def ones (s : Finset I) (x : Cube I) : Finset I := s.filter (fun i => x i = true)

omit [Fintype I] [DecidableEq I] in
theorem tally_eq (s : Finset I) (x : Cube I) :
    tally s x = 2 * (ones s x).card - (s.card : ℝ) := by
  have he (i : I) : bit (x i) = 2 * (if x i then (1:ℝ) else 0) - 1 := by
    cases x i <;> simp [bit]
    ring
  simp only [tally,he,sum_sub_distrib,← mul_sum,sum_boole,sum_const,nsmul_eq_mul,mul_one,ones]

theorem layer (s : Finset I) (k : ℕ) :
    (univ.filter (fun x : Cube I => (ones s x).card = k)).card =
      s.card.choose k * 2^(Fintype.card I - s.card) := by
  rw [← card_powersetCard,← card_compl,← card_powerset,← card_product]
  let g (p : Finset I × Finset I) (i : I) := decide (i ∈ p.1 ∪ p.2)
  have he (p : Finset I × Finset I) (hp : p ∈ s.powersetCard k ×ˢ sᶜ.powerset) :
      ones s (g p) = p.1 ∧ ones sᶜ (g p) = p.2 := by
    obtain ⟨hl,hr⟩ := mem_product.mp hp
    have h₁ := (mem_powersetCard.mp hl).1
    have h₂ := mem_powerset.mp hr
    constructor <;> ext i <;> simp only [ones,g,mem_filter,decide_eq_true_eq,mem_union] <;>
      grind [Finset.mem_compl]
  refine card_bij' (fun x _ => (ones s x, ones sᶜ x)) (fun p _ => g p) ?_ ?_ ?_ ?_
  · intro x hx
    exact mem_product.mpr ⟨mem_powersetCard.mpr ⟨filter_subset _ _,(mem_filter.mp hx).2⟩,
      mem_powerset.mpr (filter_subset _ _)⟩
  · intro p hp
    rw [mem_filter,(he _ hp).1]
    exact ⟨mem_univ _,(mem_powersetCard.mp (mem_product.mp hp).1).2⟩
  · intro x _
    funext i
    rw [Bool.eq_iff_iff]
    simp only [g,ones,decide_eq_true_eq,mem_union,mem_filter,mem_compl]
    tauto
  intro p hp
  exact Prod.ext (he p hp).1 (he p hp).2

end

end Mettapedia.Combinatorics.WitnessRigidity.ProjectionAdvice
