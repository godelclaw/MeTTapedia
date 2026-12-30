import Mettapedia.Combinatorics.WitnessRigidity.TwoFamiliesRatio

/-!
# Distinct terms are necessary even with extra width
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.TwoFamilies
open Finset Module
open scoped Classical

noncomputable section

variable {I J : Type} {S T E R A B X Y Z U V : Finset I} {i j : I}
variable {d n m t k r a b : ℕ} {L : Finset J} {P Q : J → Finset I}

variable {x y z : I} {M D N u : ℕ} {G H : Finset (Finset I)} {C : Finset I → Finset I}
variable {F : I → ℝ} {w : Fin (b+1) → J → ℝ} {f g : J → ℝ}

open PairGround PersistentProbe

variable {s h c e : ℕ}

theorem many [Fintype I] [Fintype J] (hb : 2 ≤ b) (hu : Fintype.card I = a+(s+1))
    (he : Agrees G H b) (ha : ∀ A ∈ H, A.card ≤ a) (P : J → Finset I)
    (hc : ∀ j, (P j).card ≤ b) (hp : ∀ j, DNF G (P j))
    (hh : ∀ K, Clique G K → s < K.card → ∀ i j, P i ⊆ K → P j ⊆ K → i = j) :
    Fintype.card J ≤ H.card := by
  choose F hf hd using fun j => (he _ (hc j)).mp (hp j)
  have hi : Function.Injective F := by
    intro i j h
    have hl : s < (univ \ F i).card := by
      rw [card_sdiff_of_subset (subset_univ _),card_univ,hu]
      have := ha _ (hf i)
      omega
    apply hh _ (free_clique he hb (hf i) univ) hl i j
    · exact fun _ hx => mem_sdiff.mpr ⟨mem_univ _,disjoint_right.mp (hd i) hx⟩
    rw [h]
    exact fun _ hx => mem_sdiff.mpr ⟨mem_univ _,disjoint_right.mp (hd j) hx⟩
  have hs : univ.image F ⊆ H := image_subset_iff.mpr fun _ _ => hf _
  rw [← card_univ,← card_image_of_injective _ hi]
  exact card_le_card hs

theorem padded_lower (hb : 2 ≤ b)
    (hu : s*h+s.choose b*(s+c+1-b)+e = a+(s+c+1))
    {H : Finset (Finset (Site s b h c e))} (he : Agrees (padded s b h c e) H b)
    (ha : ∀ A ∈ H, A.card ≤ a+c) : s.choose b * h^b ≤ H.card := by
  have hv : Fintype.card (Site s b h c e) = a+c+(s+1) := by
    rw [site_card,hu]; omega
  rw [← pick_card]
  refine many hb hv he ha (front c e) (fun p => (front_card p c e).le)
    (fun p => padded_iff.mpr ⟨_,subset_union_left⟩) ?_
  intro K hk hl i j hi hj
  exact front_unique (hi.trans (hk.forced hl j hj))

theorem concrete :
    ∃ (I : Type) (inst : Fintype I) (G : Finset (Finset I)),
      @Fintype.card I inst = 36 ∧ G.card = 300 ∧ (∀ E ∈ G, E.card = 32) ∧
        (∀ H, Agrees G H 2 → (∀ E ∈ H, E.card ≤ 32) → G ⊆ H) ∧
        ∃ H : Finset (Finset I), H.card ≤ 289 ∧ Agrees G H 2 := by
  have hu : 3*10 + Nat.choose 3 2*(3+1-2)+0 = 32+(3+1) := by decide
  have hw : ∀ E ∈ padded 3 2 10 0 0, E.card = 32 :=
    fun _ h => padded_width (by decide : 2 ≤ 3) hu h
  obtain ⟨H,hc,he,_⟩ := two_upper (fun _ h => (hw _ h).le)
  exact ⟨_,inferInstance,padded 3 2 10 0 0,by rw [site_card]; decide,
    by rw [padded_card]; decide,hw,
    fun _ => forced le_rfl (by decide : 2 ≤ 3) hu,H,hc,he⟩

end

end Mettapedia.Combinatorics.WitnessRigidity.TwoFamilies
