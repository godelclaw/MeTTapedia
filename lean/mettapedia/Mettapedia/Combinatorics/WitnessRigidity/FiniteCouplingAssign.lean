import Mettapedia.Combinatorics.WitnessRigidity.FiniteCouplingCompatible

/-!
# Simultaneous gains from distinct external coordinates
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.FiniteCoupling
open Finset Real Concentration ReadProduct
open scoped Classical BigOperators

noncomputable section

variable {I X J : Type*} {U : J → Finset I} {S T : Finset I} {i : I} {j : J}

variable [Fintype I] {N : Finset I}

variable {D : I → Finset I}

def external (D : I → Finset I) (S T : Finset I) := (S.biUnion D) \ T

omit [Fintype I] in
theorem assignment (D : I → Finset I) (S T : Finset I) :
    ∃ U : I → Finset I, Apart U ∧ (∀ j, U j ⊆ D j) ∧
      (∀ i ∈ T, ∀ j, i ∉ U j) ∧ ∑ j ∈ S, (U j).card = (external D S T).card := by
  let W := external D S T
  have he (i : I) : ∃ j, i ∈ W → j ∈ S ∧ i ∈ D j := by
    by_cases h : i ∈ W
    · obtain ⟨j,hj,hi⟩ := mem_biUnion.mp (mem_sdiff.mp h).1
      exact ⟨j,fun _ => ⟨hj,hi⟩⟩
    exact ⟨i,fun hh => (h hh).elim⟩
  choose f hf using he
  refine ⟨fun j => W.filter (fun i => f i = j),?_,?_,?_,?_⟩
  · intro j k i hj hk
    exact (mem_filter.mp hj).2.symm.trans (mem_filter.mp hk).2
  · intro j i hi
    obtain ⟨h,rfl⟩ := mem_filter.mp hi
    exact (hf i h).2
  · intro i hi j hj
    exact (mem_sdiff.mp (mem_filter.mp hj).1).2 hi
  exact (card_eq_sum_card_fiberwise (s := W) (t := S) (f := f)
    (fun i hi => (hf i hi).1)).symm

/-- Assign every external coordinate once. The neighborhoods D j can
overlap arbitrarily, including on coordinates assigned to a different j. -/
theorem simultaneous (hd : ∀ i, (D i).card ≤ 100) (S T : Finset I) :
    ∃ σ : Equiv.Perm (Word I), (∀ i ∈ T, ∀ x, σ x i = x i) ∧
      77637/100000*(S.card:ℝ) -
        13055/1000000*(100*S.card - ((external D S T).card:ℝ)) ≤
        ∑ i ∈ S, gain (D i) (D i) σ := by
  obtain ⟨U,hu,hs,ht,he⟩ := assignment D S T
  obtain ⟨σ,hσ,hg⟩ := compatible hu hs hd
  refine ⟨σ,fun i hi => hσ i (ht i hi),?_⟩
  have hl := sum_le_sum (s := S) (fun j _ => hg j)
  simp only [floorGain,sum_sub_distrib,← mul_sum,sum_const,nsmul_eq_mul,← Nat.cast_sum,
    he] at hl
  linarith only [hl]

end

end Mettapedia.Combinatorics.WitnessRigidity.FiniteCoupling
