import Mettapedia.Combinatorics.WitnessRigidity.TwoFamiliesNormalize

/-!
# A counting lower bound for row-weight restricted covering arrays
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.TwoFamilies
open Finset Module
open scoped Classical

noncomputable section

variable {I J : Type} {S T E R A B X Y Z U V : Finset I} {i j : I}
variable {d n m t k r a b : ℕ} {L : Finset J} {P Q : J → Finset I}

variable {x y z : I} {M D N u : ℕ} {G H : Finset (Finset I)} {C : Finset I → Finset I}
variable {F : I → ℝ} {w : Fin (b+1) → J → ℝ} {f g : J → ℝ}

variable [Fintype I] [Fintype J] {B A : Finset (I ⊕ I × J)}
variable {D' : Finset (Finset (I ⊕ I × J))} {c q : ℕ}

theorem ArrayCovers.capacity (h : ArrayCovers G b) :
    (Fintype.card I).choose b ≤ ∑ S ∈ G, S.card.choose b := by
  have hh : (univ : Finset I).powersetCard b ⊆ G.biUnion (fun S => S.powersetCard b) := by
    intro X hx
    have hc := (mem_powersetCard.mp hx).2
    obtain ⟨S,hs,hx,_⟩ := h X ∅ (by simp) (by simp [hc])
    exact mem_biUnion.mpr ⟨_,hs,mem_powersetCard.mpr ⟨hx,hc⟩⟩
  have := (card_le_card hh).trans card_biUnion_le
  simpa only [card_powersetCard,card_univ] using this

theorem ArrayCovers.row_cap (h : ArrayCovers G b) (hw : ∀ S ∈ G, S.card ≤ k) :
    (Fintype.card I).choose b ≤ G.card * k.choose b := by
  apply h.capacity.trans
  simpa using sum_le_sum (s := G) fun S hS => Nat.choose_le_choose b (hw _ hS)

theorem ArrayCovers.compulsory (h : ArrayCovers G b) (hw : ∀ S ∈ G, S.card ≤ b) :
    univ.powersetCard b ⊆ G := by
  intro X hx
  have hc := (mem_powersetCard.mp hx).2
  obtain ⟨S,hs,hx,_⟩ := h X ∅ (by simp) (by simp [hc])
  exact (eq_of_subset_of_card_le hx ((hw _ hs).trans hc.ge)).symm ▸ hs

theorem free_cap (hj : Fintype.card J = c+2) (hb : 2 ≤ b)
    (he : Agrees (code J G) D' b)
    (hw : ∀ A ∈ D', A.card ≤ Fintype.card I + k*(c+1)+c) :
    ∀ S ∈ D'.image free, S.card ≤ k := by
  intro S hs
  obtain ⟨A,ha,rfl⟩ := mem_image.mp hs
  have h := (card_le_card (respects_pads hb he ha)).trans (hw A ha)
  rw [term_width hj] at h
  by_contra! hlt
  have hh := Nat.mul_le_mul_right (c+1) (show k+1 ≤ (free A).card from hlt)
  rw [add_mul,one_mul] at hh
  omega

theorem capped_rows (hj : Fintype.card J = c+2) (hb : 2 ≤ b) (h : ArrayCovers G b)
    (he : Agrees (code J G) D' b)
    (hw : ∀ A ∈ D', A.card ≤ Fintype.card I + k*(c+1)+c) :
    (Fintype.card I).choose b ≤ D'.card * k.choose b := by
  obtain ⟨j⟩ : Nonempty J := Fintype.card_pos_iff.mp (by omega)
  have hc := (array_iff j h).mp (normalize h hb he)
  exact (hc.row_cap (free_cap hj hb he hw)).trans (Nat.mul_le_mul_right _ card_image_le)

end

end Mettapedia.Combinatorics.WitnessRigidity.TwoFamilies
