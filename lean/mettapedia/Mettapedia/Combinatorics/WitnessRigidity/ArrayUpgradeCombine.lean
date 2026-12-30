import Mettapedia.Combinatorics.WitnessRigidity.ArrayUpgradePooling

/-!
# Combining disjoint sets of obligations without introducing new conflicts
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.ArrayUpgrade
open Finset
open scoped Classical

noncomputable section

open TwoFamilies ArraySpread

variable {I J K : Type} {S T U : Finset I} {V A B R : Finset (Finset I)} {i j : I}
variable {u n m b k d t w : ℕ}


theorem Partial.join (ha : Partial V T u A) (hb : Partial V (S \ T) u B) :
    Partial V S u (A ∪ B) := by
  refine ⟨fun R hr => (mem_union.mp hr).elim (ha.small _) (hb.small _),?_⟩
  intro i hi j hd
  by_cases ht : i ∈ T
  · obtain ⟨R,hr,hh⟩ := ha.repairs i ht _ hd
    exact ⟨R,mem_union_left _ hr,hh⟩
  obtain ⟨R,hr,hh⟩ := hb.repairs i (mem_sdiff.mpr ⟨hi,ht⟩) _ hd
  exact ⟨R,mem_union_right _ hr,hh⟩

theorem Partial.combine [Fintype I] (ha : Partial V S u A) (hb : Partial V (univ \ S) u B) :
    Repairs V (A ∪ B) :=
  fun i j hd => (ha.join hb).repairs i (mem_univ _) j hd

theorem weight_code (h : Recognizes V u) (hu : 0 < u) (ht : 0 < t) (hd : 0 < d)
    (hs : ∀ i ∈ S, (column V i).card ≤ t^d) :
    ∃ A, Partial V S u A ∧ A.card*u ≤ d*(S.card+t*(u-1)) := by
  let f : I → Fin (t^d) := fun i =>
    ⟨(rank h i).val % t^d, Nat.mod_lt _ (pow_pos ht d)⟩
  obtain ⟨A,ha,hc⟩ := code S f hu hd (t := t) (Fintype.card_fin _).le
  have he (i) (hi : i ∈ S) : (f i).val = (rank h i).val := by
    apply Nat.mod_eq_of_lt
    have := h.positive i
    have := hs i hi
    simp only [rank]
    omega
  refine ⟨A,⟨ha.small,?_⟩,hc⟩
  intro i hi j hh
  apply ha.separates _ hi _
  by_cases hj : j ∈ S
  · exact Or.inr fun hf => h.distinct hh
      (Fin.ext (by rw [← he i hi,← he j hj,hf]))
  exact Or.inl hj

end

end Mettapedia.Combinatorics.WitnessRigidity.ArrayUpgrade
