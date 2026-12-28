import Mettapedia.Combinatorics.WitnessRigidity.OrderDisclosureRelation

/-!
# The number of possible histories per extra test
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.OrderDisclosure
open Finset DecisionObserver ObserverDensity
open scoped Classical

variable {I : Type*} [Fintype I]

noncomputable section

variable {X J : Type*} {f : X → J} {L : Finset J} {A B C : Finset X}

def Transversal (f : X → J) (L : Finset J) (A : Finset X) :=
  A.image f = L ∧ Set.InjOn f A

theorem Transversal.size (h : Transversal f L A) : A.card = L.card := by
  rw [← h.1,card_image_of_injOn h.2]

theorem Transversal.recover (ha : Transversal f L A) (hb : Transversal f L B)
    (hc : Transversal f L C) (h : B \ A = C \ A) : B = C := by
  apply eq_of_subset_of_card_le _ (by rw [hb.size,hc.size])
  intro x hx
  by_cases he : x ∈ A
  · have hh : f x ∈ C.image f := by rw [hc.1,← hb.1]; exact mem_image_of_mem f hx
    obtain ⟨y,hy,hyx⟩ := mem_image.mp hh
    by_cases ha' : y ∈ A
    · rwa [← ha.2 ha' he hyx]
    have hg : y ∈ B \ A := h.symm ▸ mem_sdiff.mpr ⟨hy,ha'⟩
    rwa [← hb.2 (mem_sdiff.mp hg).1 hx hyx]
  have hg : x ∈ C \ A := h ▸ mem_sdiff.mpr ⟨hx,he⟩
  exact (mem_sdiff.mp hg).1

theorem alternatives {H : Finset (Finset X)} {U : Finset X}
    (ht : ∀ B ∈ H, Transversal f L B) (hs : ∀ B ∈ H, B ⊆ U) :
    H.card * 2 ^ L.card ≤ 2 ^ U.card := by
  rcases H.eq_empty_or_nonempty with h0|hne
  · simp [h0]
  obtain ⟨A,hA⟩ := hne
  have hh : H.card ≤ (U \ A).powerset.card := by
    apply card_le_card_of_injOn (fun B => B \ A)
    · intro B hB
      exact mem_powerset.mpr (sdiff_subset_sdiff (hs B hB) (Subset.refl _))
    intro B hB C hC he
    exact (ht A hA).recover (ht B hB) (ht C hC) he
  rw [card_powerset,card_sdiff_of_subset (hs A hA)] at hh
  have ha := (ht A hA).size
  calc
    _ ≤ 2 ^ (U.card - A.card) * 2 ^ A.card :=
      Nat.mul_le_mul hh (by rw [ha])
    _ = _ := by rw [← pow_add,Nat.sub_add_cancel (card_le_card (hs A hA))]

theorem capacity {H : Finset (Finset X)} (ht : ∀ B ∈ H, Transversal f L B) :
    H.card * 2 ^ L.card ≤ 2 ^ (H.biUnion id).card :=
  alternatives ht fun B hB _ hx => mem_biUnion.mpr ⟨B,hB,hx⟩

end

end Mettapedia.Combinatorics.WitnessRigidity.OrderDisclosure
