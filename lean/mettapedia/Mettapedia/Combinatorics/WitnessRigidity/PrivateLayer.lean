import Mettapedia.Combinatorics.WitnessRigidity.PrivateColor

/-!
# A distance layer selects a private point on a face through its center
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.PrivateFaces
open Finset CrossRead RereadGap
open scoped Classical

noncomputable section

variable {A L V K : Type*} [Fintype L] [Fintype A]
variable {H : Finset (Finset A)} {e : (A → L) → V} {F : K → Finset V}

variable {X : Type*}

theorem anchor_columns (b : X → A → L) (he : Function.Injective e)
    (h : ∀ y, ∃ x, y ∈ basis H (b x)) :
    ∃ F : X × Fin (Fintype.card A+1) → Finset V, Exhausts H e F := by
  let F (i : X × Fin (Fintype.card A+1)) := (layer (b i.1) i.2.val).image e
  refine ⟨F,fun y => ?_⟩
  obtain ⟨x,hx⟩ := h y
  obtain ⟨S,hs,hy,hu⟩ := private_layer hx
  let i : Fin (Fintype.card A+1) := ⟨price (b x) y,Nat.lt_succ_of_le (card_le_univ _)⟩
  refine ⟨(x,i),S,hs,mem_image_of_mem e hy,fun z hz h' => hu z ?_ h'⟩
  obtain ⟨z',hz',hh⟩ := mem_image.mp hz
  exact he hh ▸ hz'

def directionsAt (A : Type*) [Fintype A] (t : ℕ) :=
  (univ : Finset A).powersetCard t

theorem frequent_symbol (y : A → L) {t : ℕ} (ht : t * Fintype.card L < Fintype.card A) :
    ∃ a : L, t < (univ.filter fun i => y i = a).card := by
  by_contra! h
  have hh := sum_le_sum (s := univ) (fun a _ => h a)
  rw [← card_eq_sum_card_fiberwise (s := univ) (t := univ) (f := y) (fun _ _ => mem_univ _),
    card_univ,sum_const,card_univ,smul_eq_mul,mul_comm] at hh
  omega

theorem cube_columns (he : Function.Injective e) {t : ℕ}
    (ht : t * Fintype.card L < Fintype.card A) :
    ∃ F : L × Fin (Fintype.card A+1) → Finset V, Exhausts (directionsAt A (t+1)) e F := by
  apply anchor_columns (fun c _ => c) he
  intro y
  obtain ⟨a,ha⟩ := frequent_symbol y ht
  obtain ⟨S,hs,hq⟩ := le_card_iff_exists_subset_card.mp (show t+1 ≤ _ from ha)
  exact ⟨a,basis_iff.mpr ⟨S,mem_powersetCard.mpr ⟨subset_univ _,hq⟩,
    fun _ hi => (mem_filter.mp (hs hi)).2⟩⟩

end

end Mettapedia.Combinatorics.WitnessRigidity.PrivateFaces
