import Mettapedia.Combinatorics.WitnessRigidity.ArrayBandPad

/-!
# Assigning either one or two local incidences per object
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.ArrayBand
open Finset
open scoped Classical

noncomputable section

open TwoFamilies ArraySpread ArrayUpgrade

variable {I J K : Type} {S T U : Finset I} {V A B R : Finset (Finset I)} {i j : I}
variable {u n m b k d t w p r l s q a g : ℕ}

variable {G H : Finset I} {Z : I → Finset J} {X Y : Finset J}


def Proper (V : Finset (Finset I)) (G : Finset I) (f : I → J) :=
  ∀ i ∈ G, ∀ j ∈ G, Deficit V i j → f i ≠ f j

theorem single [Fintype J] (f : I → J) (hk : 0 < k) (hd : Proper V G f) :
    ∃ A, Partial V G k A ∧ (∀ T ∈ A, T ⊆ G) ∧ work A ≤ G.card ∧
      A.card*k ≤ G.card+Fintype.card J*(k-1) := by
  obtain ⟨A,h,hc⟩ := partitioned G f hk
  refine ⟨A,⟨h.cap,?_⟩,h.inside,h.cost,hc⟩
  intro i hi j hh
  obtain ⟨T,ht,he,hs⟩ := h.hit _ hi
  exact ⟨T,ht,he,fun hj => hd _ hi _ (h.inside _ ht hj) hh (hs _ hj)⟩

theorem double (f : I → Fin b × Fin b) (hk : 0 < k) (hd : Proper V G f) :
    ∃ A, Partial V G k A ∧ (∀ T ∈ A, T ⊆ G) ∧ work A ≤ 2*G.card ∧
      A.card*k ≤ 2*(G.card+b*(k-1)) := by
  obtain ⟨A,ha,hA⟩ := partitioned G (fun i => (f i).1) hk
  obtain ⟨B,hb,hB⟩ := partitioned G (fun i => (f i).2) hk
  rw [Fintype.card_fin] at hA hB
  refine ⟨A ∪ B,⟨fun T ht => (mem_union.mp ht).elim (ha.cap _) (hb.cap _),?_⟩,
    fun T ht => (mem_union.mp ht).elim (ha.inside _) (hb.inside _),?_,?_⟩
  · intro i hi j hh
    obtain ⟨T,ht,he,hs⟩ := ha.hit _ hi
    obtain ⟨U,hu,hg,hv⟩ := hb.hit _ hi
    by_cases hj : j ∈ T
    · exact ⟨U,mem_union_right _ hu,hg,fun hj' =>
        hd _ hi _ (ha.inside _ ht hj) hh (Prod.ext (hs _ hj) (hv _ hj'))⟩
    exact ⟨T,mem_union_left _ ht,he,hj⟩
  · rw [two_mul]
    exact (work_union _ _).trans (Nat.add_le_add ha.cost hb.cost)
  apply (Nat.mul_le_mul_right _ (card_union_le ..)).trans
  rw [add_mul,two_mul]
  exact Nat.add_le_add hA hB

end

end Mettapedia.Combinatorics.WitnessRigidity.ArrayBand
