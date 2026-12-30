import Mettapedia.Combinatorics.WitnessRigidity.ArrayUpgradeContainment

/-!
# All but the last point in each chain cost a positive incidence
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.ArrayUpgrade
open Finset
open scoped Classical

noncomputable section

open TwoFamilies

variable {F : Type} [Field F] [Fintype F] {h p r t u : ℕ}

variable {i j : Object F h} {V A B : Finset (Finset (Object F h))}


theorem difference {I : Type} [DecidableEq I] {V B : Finset (Finset I)} (hb : ArrayCovers B 2) :
    Repairs V (B \ V) := by
  intro i j hd
  obtain ⟨r,hi,hj⟩ := hb.bits hd.1 True False
  have ha := column_mem.mp (hi.mpr trivial)
  have hc : j ∉ r.val := fun h => hj.mp (column_mem.mpr h)
  exact ⟨r.val,mem_sdiff.mpr ⟨r.property,fun hh => hc ((deficit_iff.mp hd).2 _ hh ha)⟩,
    ha,hc⟩

def tails (F : Type) [Fintype F] (h : ℕ) :=
  (univ : Finset (F × F)) ×ˢ (univ.image (Fin.castSucc : Fin h → Fin (h+1)))

omit [Field F] in
theorem tails_card (hp : Fintype.card F = p) : (tails F h).card = p^2*h := by
  unfold tails
  rw [card_product,card_image_of_injective _ (Fin.castSucc_injective h)]
  simp [Fintype.card_prod,hp,pow_two]

theorem tail_charge (i : Object F h) (hi : i ∈ tails F h) :
    ∃ j, Deficit (chains F h) i j := by
  obtain ⟨k,_,he⟩ := mem_image.mp (mem_product.mp hi).2
  exact ⟨(i.1,Fin.last h),chain_deficit.mpr ⟨rfl,by rw [← he]; exact k.castSucc_lt_last⟩⟩

theorem chain_lower (hp : Fintype.card F = p) (hs : chains F h ⊆ B)
    (hb : ArrayCovers B 2) (hw : ∀ T ∈ B, T.card ≤ p*(h+1)) :
    p*h ≤ (B.card-(chains F h).card)*(h+1) := by
  have hc := (difference (V := chains F h) hb).obligatory
    (fun T ht => hw T (mem_sdiff.mp ht).1) tail_charge
  rw [card_sdiff_of_subset hs,tails_card hp,pow_two,mul_assoc,mul_left_comm (B.card-_) p] at hc
  exact le_of_mul_le_mul_left hc (hp ▸ Fintype.card_pos : 0 < p)

theorem chain_rows (hp : Fintype.card F = p) : p^2 ≤ (chains F h).card := by
  have hh := (chain_recognizes (h := h) hp).demand.pair
  simp only [Object,Fintype.card_prod,Fintype.card_fin,hp] at hh
  rw [show p*p*(h+1) = p*(p*(h+1)) by ring,mul_pow] at hh
  have he : 0 < p := hp ▸ Fintype.card_pos
  exact le_of_mul_le_mul_right hh (by positivity)

end

end Mettapedia.Combinatorics.WitnessRigidity.ArrayUpgrade
