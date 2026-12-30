import Mettapedia.Combinatorics.WitnessRigidity.ArrayCoalitionSingletons

/-!
# A bounded incidence structure determines every adversarial budget
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.ArrayCoalition
open Finset
open scoped Classical

noncomputable section

open TwoFamilies ArraySpread ArrayUpgrade ArrayBand

variable {I J K : Type} {S T U : Finset I} {V A B R : Finset (Finset I)} {i j : I}
variable {u n m b k d t w p r l s q a g : ℕ}

variable [Fintype I]


def response (V : Finset (Finset I)) (i : I) (t : ℕ) (S : Finset I) :=
  (column V i).card-(S.biUnion (contact V i)).card-(t-S.card)

omit [Fintype I] in
theorem no_budget (V : Finset (Finset I)) (i : I) : visible V i 0 = (column V i).card := by
  obtain ⟨F,hF,he⟩ := minimizer (column V i) (rivals V i) 0
  have hh : F = ∅ := card_eq_zero.mp (by omega)
  simpa [visible,hh,exposed] using he.symm

theorem private_min (hi : ({i} : Finset I) ∉ V) (t : ℕ) :
    (∃ S ⊆ multiple V i, S.card ≤ t ∧ visible V i t = response V i t S) ∧
    ∀ S, S.card ≤ t → visible V i t ≤ response V i t S := by
  have hh (S : Finset I) :
      response V i t S = (exposed (column V i) (rivals V i) S).card-(t-S.card) := by
    unfold response
    suffices he : (S.biUnion (contact V i)).card + (exposed (column V i) (rivals V i) S).card =
        (column V i).card by omega
    have he := card_sdiff_add_card_eq_card (show S.biUnion (contact V i) ⊆ column V i by
      intro x hx
      obtain ⟨j,_,hj⟩ := mem_biUnion.mp hx
      exact (mem_filter.mp hj).1)
    have hsub : column V i \ S.biUnion (contact V i) = exposed (column V i) (rivals V i) S := by
      ext x
      simp only [mem_sdiff,mem_biUnion,mem_exposed,contact,affected,mem_filter]
      grind
    rw [hsub,add_comm] at he
    exact he
  constructor
  · have hu : ∀ j ∉ multiple V i, (contact V i j).card ≤ 1 :=
      fun j hj => le_of_not_gt fun h => hj (mem_filter.mpr ⟨mem_univ _,h⟩)
    obtain ⟨S,hs,hc,he⟩ := reduced (maskable hi) _ hu t
    refine ⟨S,hs,hc,?_⟩
    rw [hh,visible,he]
    have := accounting (column V i) (rivals V i) S
    omega
  intro S hs
  rw [hh]
  exact supplement (maskable hi) hs

theorem defect_le (h : Budget V k (base (Fintype.card I) k) s) (i : I) :
    defect V i k ≤ (k-1)*(s+1) := by
  have hk := h.valid
  have hh := rounding (Fintype.card I-1) (by omega : 0 < k-1)
  change (k-1)*base (Fintype.card I) k < _ at hh
  unfold defect
  apply Nat.sub_le_iff_le_add.mpr
  linarith [Nat.mul_le_mul_left (k-1) (h.each i)]

theorem compact (h : Budget V k (base (Fintype.card I) k) s)
    (hi : ({i} : Finset I) ∉ V) :
    (multiple V i).card ≤ (k-1)*(s+1) ∧
    ((multiple V i).biUnion (contact V i)).card ≤ 2*((k-1)*(s+1)) ∧
    ∀ t r, r ≤ visible V i t ↔
      ∀ S ⊆ multiple V i, S.card ≤ t → r ≤ response V i t S := by
  obtain ⟨ha,hb⟩ := size_multiple h.cover h.cap i
  have hh := defect_le h i
  refine ⟨ha.trans hh,hb.trans (Nat.mul_le_mul_left _ hh),fun t r => ?_⟩
  obtain ⟨⟨S,hs,hc,he⟩,hu⟩ := private_min hi t
  exact ⟨fun h T _ ht => h.trans (hu T ht),fun h => he.symm ▸ h S hs hc⟩

end

end Mettapedia.Combinatorics.WitnessRigidity.ArrayCoalition
