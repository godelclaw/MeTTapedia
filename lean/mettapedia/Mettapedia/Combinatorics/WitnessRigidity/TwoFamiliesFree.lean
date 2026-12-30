import Mettapedia.Combinatorics.WitnessRigidity.TwoFamiliesCompile

/-!
# Clique-free uniform systems force every term under rewriting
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

def Free (G : Finset (Finset I)) (b : ℕ) :=
  ∀ S : Finset I, S.card = b+1 → ¬ S.powersetCard b ⊆ G

theorem terms_card (hg : ∀ B ∈ G, B ⊆ U) : (terms U G).card = G.card := by
  refine card_image_of_injOn ?_
  intro B hb T ht he
  change U \ B = U \ T at he
  exact (Finset.sdiff_sdiff_eq_self (hg _ hb)).symm.trans
    ((congrArg (U \ ·) he).trans (Finset.sdiff_sdiff_eq_self (hg _ ht)))

theorem terms_width (hu : U.card = a+b)
    (hg : ∀ B ∈ G, B ⊆ U ∧ B.card = b) (he : E ∈ terms U G) : E.card = a := by
  obtain ⟨B,hb,rfl⟩ := mem_image.mp he
  obtain ⟨hs,hc⟩ := hg _ hb
  rw [card_sdiff_of_subset hs,hu,hc,Nat.add_sub_cancel]

theorem Free.limit (hf : Free G b) (hg : ∀ B ∈ G, B.card = b)
    (he : Agrees (terms U G) H b) (ha : A ∈ H) : (U \ A).card ≤ b := by
  by_contra! h
  obtain ⟨S,hs,hc⟩ := exists_subset_card_eq (show b+1 ≤ (U \ A).card from h)
  apply hf _ hc
  intro B hb
  obtain ⟨hb,hk⟩ := mem_powersetCard.mp hb
  have hh := hb.trans hs
  have hd : DNF H B := ⟨_,ha,disjoint_right.mpr fun _ hi => (mem_sdiff.mp (hh hi)).2⟩
  obtain ⟨T,ht,ht'⟩ := terms_iff.mp ((he _ hk.le).mpr hd)
  rw [inter_eq_left.mpr (hh.trans sdiff_subset)] at ht'
  exact (eq_of_subset_of_card_le ht' (by rw [hk,hg _ ht])).symm ▸ ht

theorem Free.required (hf : Free G b)
    (hg : ∀ B ∈ G, B ⊆ U ∧ B.card = b) (he : Agrees (terms U G) H b) :
    G ⊆ terms U H := by
  intro B hb
  obtain ⟨hs,hc⟩ := hg _ hb
  have hd : DNF (terms U G) B := terms_iff.mpr ⟨_,hb,inter_subset_left⟩
  obtain ⟨A,ha,hh⟩ := (he _ hc.le).mp hd
  have hl := hf.limit (fun _ h => (hg _ h).2) he ha
  have ht : B ⊆ U \ A := fun _ hi => mem_sdiff.mpr ⟨hs hi,disjoint_right.mp hh hi⟩
  exact mem_image.mpr ⟨_,ha,(eq_of_subset_of_card_le ht (hl.trans hc.ge)).symm⟩

theorem Free.lower (hf : Free G b)
    (hg : ∀ B ∈ G, B ⊆ U ∧ B.card = b) (he : Agrees (terms U G) H b) :
    G.card ≤ H.card := (card_le_card (hf.required hg he)).trans card_image_le

end

end Mettapedia.Combinatorics.WitnessRigidity.TwoFamilies
