import Mettapedia.Combinatorics.WitnessRigidity.TwoFamiliesRefine

/-!
# A sharp penalty for overlaps in the Kraft inequality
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

theorem kraft_two (ha : ∀ E ∈ G, E.card ≤ a) (hm : ∀ T ∈ H, Minimal G T)
    (hb : ∀ T ∈ H, T.card ≤ b+2) (hx : X ∈ G) (hy : Y ∈ G) :
    (∑ T ∈ H, a^(b+2-T.card)) ≤
      ((X ∩ Y).card*a + (X \ Y).card*(Y \ X).card)*a^b := by
  let L := (X ∩ Y).image (fun i => {i} : I → Finset I)
  let R := ((X \ Y) ×ˢ (Y \ X)).image (fun p => ({p.1,p.2} : Finset I))
  have hs : ∀ T ∈ H, Positive (L ∪ R) T := by
    intro T ht
    obtain ⟨i,hi,hi'⟩ := (hm _ ht).cover _ hx
    obtain ⟨j,hj,hj'⟩ := (hm _ ht).cover _ hy
    by_cases hn : i ∈ Y
    · exact ⟨_,mem_union_left R (mem_image_of_mem _ (mem_inter.mpr ⟨hi',hn⟩)),
        singleton_subset_iff.mpr hi⟩
    by_cases hn' : j ∈ X
    · exact ⟨_,mem_union_left R (mem_image_of_mem _ (mem_inter.mpr ⟨hn',hj'⟩)),
        singleton_subset_iff.mpr hj⟩
    have hp : (i,j) ∈ (X \ Y) ×ˢ (Y \ X) :=
      mem_product.mpr ⟨mem_sdiff.mpr ⟨hi',hn⟩,mem_sdiff.mpr ⟨hj',hn'⟩⟩
    exact ⟨_,mem_union_right L (mem_image_of_mem _ hp),
      insert_subset hi (singleton_subset_iff.mpr hj)⟩
  let f (T : Finset I) := a^(b+2-T.card)
  have hl : ∑ T ∈ L, f T ≤ (X ∩ Y).card * a^(b+1) := by
    apply (sum_image_le_of_nonneg fun _ _ => Nat.zero_le _).trans
    simp [f]
  have hr : ∑ T ∈ R, f T ≤ (X \ Y).card * (Y \ X).card * a^b := by
    apply (sum_image_le_of_nonneg fun _ _ => Nat.zero_le _).trans
    have hh : ∀ p ∈ (X \ Y) ×ˢ (Y \ X), f {p.1,p.2} = a^b := by
      intro p hp
      obtain ⟨hi,hj⟩ := mem_product.mp hp
      have hn : p.1 ≠ p.2 := fun h =>
        (mem_sdiff.mp hi).2 (h.symm ▸ (mem_sdiff.mp hj).1)
      simp [f,hn]
    rw [sum_congr rfl hh,sum_const,card_product,smul_eq_mul]
  apply (kraft_refine ha hm hb _ hs).trans
  have hh : (∑ T ∈ L ∪ R, f T) + ∑ T ∈ L ∩ R, f T =
      (∑ T ∈ L, f T) + ∑ T ∈ R, f T := sum_union_inter
  change (∑ T ∈ L ∪ R, f T) ≤ _
  rw [add_mul,mul_assoc,← pow_succ']
  omega

theorem penalty (ha : ∀ E ∈ G, E.card ≤ a) (hm : ∀ T ∈ H, Minimal G T)
    (hb : ∀ T ∈ H, T.card ≤ b+2) (hx : X ∈ G) (hy : Y ∈ G) :
    (∑ T ∈ H, a^(b+2-T.card)) + (X ∩ Y).card*(a-(X ∩ Y).card)*a^b ≤ a^(b+2) := by
  have hs := card_le_card (inter_subset_left (s₁ := X) (s₂ := Y))
  have hu := ha _ hx
  have hv := ha _ hy
  have hx' : (X \ Y).card ≤ a-(X ∩ Y).card := by rw [card_sdiff,inter_comm Y X]; omega
  have hy' : (Y \ X).card ≤ a-(X ∩ Y).card := by rw [card_sdiff]; omega
  have hh := (kraft_two ha hm hb hx hy).trans
    (Nat.mul_le_mul_right _ (Nat.add_le_add_left (Nat.mul_le_mul hx' hy') _))
  apply (Nat.add_le_add_right hh _).trans
  set s := (X ∩ Y).card
  have hc : s+(a-s)=a := by omega
  rw [← add_mul,add_assoc,← add_mul,add_comm (a-s) s,hc,mul_comm s a,← mul_add,hc]
  exact le_of_eq (by ring)

end

end Mettapedia.Combinatorics.WitnessRigidity.TwoFamilies
