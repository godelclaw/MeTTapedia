import Mettapedia.Combinatorics.WitnessRigidity.TwoFamiliesLarge

/-!
# Testing a transversal determines its entire replacement term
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

variable {K A : Finset (Site s b h c e)} {H : Finset (Finset (Site s b h c e))}

theorem Clique.forced (hk : Clique (padded s b h c e) K) (hl : s < K.card)
    (p : Pick s b h) (hp : front c e p ⊆ K) : K ⊆ frame c e p := by
  obtain ⟨S,j,hj⟩ := hk.pad hl
  have he : p.1 = S := by
    apply Subtype.ext
    apply eq_of_subset_of_card_le _ (by rw [parts_size,parts_size])
    intro i hi
    exact hk.under_pad hj (hp (in_front p c e ⟨_,hi⟩))
  subst S
  rintro (⟨i,x⟩|⟨S,r⟩|z) hi
  · let u : p.1.val := ⟨_,hk.under_pad hj hi⟩
    exact (frame_left ..).mpr ⟨u,rfl,hk.same_part (hp (in_front p c e u)) hi⟩
  · exact (frame_pad ..).mpr (hk.unique_pad hj hi)
  exact (hk.no_extra z hi).elim

theorem free_clique {H' : Finset (Finset I)} (he : Agrees G H' b) (hb : 2 ≤ b)
    (ha : E ∈ H') (U : Finset I) : Clique G (U \ E) := by
  intro i hi j hj
  have hc : ({i,j} : Finset I).card ≤ b := by
    have := card_insert_le i ({j} : Finset I)
    simp only [card_singleton] at this
    omega
  apply (he _ hc).mpr
  exact ⟨_,ha,disjoint_sdiff_self_right.mono_right
    (insert_subset hi (singleton_subset_iff.mpr hj))⟩

theorem mandatory [Fintype I] {H' : Finset (Finset I)} (hb : 2 ≤ b)
    (hu : Fintype.card I = a+(s+1))
    (he : Agrees (terms univ G) H' b) (ha : ∀ A ∈ H', A.card ≤ a)
    (hf : ∀ B ∈ G, ∃ X ⊆ B, X.card ≤ b ∧
      ∀ K, Clique (terms univ G) K → s < K.card → X ⊆ K → K = B) :
    terms univ G ⊆ H' := by
  intro E hE
  obtain ⟨B,hB,rfl⟩ := mem_image.mp hE
  obtain ⟨X,hx,hc,hh⟩ := hf B hB
  have hd : DNF (terms univ G) X := terms_iff.mpr ⟨_,hB,inter_subset_left.trans hx⟩
  obtain ⟨A,hA,hx'⟩ := (he _ hc).mp hd
  have hl : s < (univ \ A).card := by
    rw [card_sdiff_of_subset (subset_univ _),card_univ,hu]
    have := ha A hA
    omega
  have hp : X ⊆ univ \ A := fun _ hi =>
    mem_sdiff.mpr ⟨mem_univ _,disjoint_right.mp hx' hi⟩
  change univ \ B ∈ H'
  rw [← hh _ (free_clique he hb hA univ) hl hp,
    Finset.sdiff_sdiff_eq_self (subset_univ _)]
  exact hA

theorem forced (hb : 2 ≤ b) (hs : b ≤ s) (hu : s*h+s.choose b*(s+1-b)+e = a+(s+1))
    {H' : Finset (Finset (Site s b h 0 e))}
    (he : Agrees (padded s b h 0 e) H' b) (ha : ∀ A ∈ H', A.card ≤ a) :
    padded s b h 0 e ⊆ H' := by
  apply mandatory hb ((site_card s b h 0 e).trans hu) he ha
  intro B hB
  obtain ⟨p,_,rfl⟩ := mem_image.mp hB
  refine ⟨_,subset_union_left,(front_card p 0 e).le,fun K hk hl hp => ?_⟩
  apply eq_of_subset_of_card_le (hk.forced hl p hp)
  rw [frame_card hs]
  omega

end

end Mettapedia.Combinatorics.WitnessRigidity.TwoFamilies
