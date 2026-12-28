import Mettapedia.Combinatorics.WitnessRigidity.PrivateChoice

/-!
# Exposure by filters as a covering by unpriced private families
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.PrivateFaces
open Finset CrossRead RereadGap Priced
open scoped Classical

noncomputable section

variable {A L V K : Type*} [Fintype L] [Fintype A]
variable {H : Finset (Finset A)} {e : (A → L) → V} {F : K → Finset V}

/-- Every designated point is isolated by some column on some allowed face. -/
def Exhausts (H : Finset (Finset A)) (e : (A → L) → V) (F : K → Finset V) :=
  ∀ y, ∃ k, ∃ S ∈ H, exposed (forget L) e F S k y

def PrivateCover (H : Finset (Finset A)) (U : K → Finset (A → L)) :=
  (∀ y, ∃ k, y ∈ U k) ∧ ∀ k, Private (face H) (fun _ _ => (0 : ℕ)) (U k)

theorem private_cover (h : Exhausts H e F) : ∃ U : K → Finset (A → L), PrivateCover H U := by
  let U (k : K) := univ.filter (fun y => ∃ S ∈ H, exposed (forget L) e F S k y)
  refine ⟨U,fun y => ?_,fun k y hy => ?_⟩
  · obtain ⟨k,hk⟩ := h y
    exact ⟨k,mem_filter.mpr ⟨mem_univ _,hk⟩⟩
  · obtain ⟨S,hs,hh⟩ := (mem_filter.mp hy).2
    refine ⟨(S,y),⟨hs,fun _ _ => rfl⟩,fun z hz h' _ => ?_⟩
    obtain ⟨_,_,he⟩ := (mem_filter.mp hz).2
    exact hh.2 z he.1 (forget_eq.mpr (fun i hi => h'.2 i (mem_sdiff.mpr ⟨mem_univ _,hi⟩)))

theorem exhausts_iff (he : Function.Injective e) :
    (∃ F : K → Finset V, Exhausts H e F) ↔
      ∃ U : K → Finset (A → L), PrivateCover H U := by
  refine ⟨fun ⟨_,h⟩ => private_cover h,?_⟩
  rintro ⟨U,hc,hp⟩
  refine ⟨fun k => (U k).image e,fun y => ?_⟩
  obtain ⟨k,hk⟩ := hc y
  obtain ⟨⟨S,d⟩,⟨hs,ha⟩,hh⟩ := hp k y hk
  refine ⟨k,S,hs,mem_image_of_mem e hk,fun z hz h => ?_⟩
  obtain ⟨z',hz',he'⟩ := mem_image.mp hz
  apply hh z (he he' ▸ hz') _ le_rfl
  exact ⟨hs,fun i hi => (forget_eq.mp h i (mem_sdiff.mp hi).2).trans (ha i hi)⟩

theorem private_lower [Fintype K] {U : K → Finset (A → L)} (h : PrivateCover H U) :
    Fintype.card (A → L) ≤ Fintype.card K * freeWidth (face (L := L) H) univ := by
  have hh : univ ⊆ univ.biUnion U := by
    intro y _
    obtain ⟨k,hk⟩ := h.1 y
    exact mem_biUnion.mpr ⟨k,mem_univ _,hk⟩
  have hu := (card_le_card hh).trans (card_biUnion_le.trans
    (sum_le_sum (s := univ) (fun k _ => card_le_width (subset_univ _) (h.2 k))))
  simpa [freeWidth,fixed] using hu

theorem lower [Fintype K] (h : Exhausts H e F) (b : A → L) :
    Fintype.card (A → L) ≤ Fintype.card K * (basis H b).card := by
  obtain ⟨U,hu⟩ := private_cover h
  exact (private_lower hu).trans (Nat.mul_le_mul_left _ (width_upper H (fun _ => 0) b))

theorem basis_invariant (H : Finset (Finset A)) (b c : A → L) :
    (basis H b).card = (basis H c).card :=
  le_antisymm (private_card (basis_private H b) c) (private_card (basis_private H c) b)

theorem dual {b c : A → L} : b ∈ basis H c ↔ c ∈ basis H b := by
  simp only [basis_iff,agrees]
  simp [eq_comm]

end

end Mettapedia.Combinatorics.WitnessRigidity.PrivateFaces
