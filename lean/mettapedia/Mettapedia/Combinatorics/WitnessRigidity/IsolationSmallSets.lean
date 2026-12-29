import Mettapedia.Combinatorics.WitnessRigidity.IsolationAnchor
import Mettapedia.Combinatorics.WitnessRigidity.LabelEquality

/-!
# Validity on small solution sets forces point separation
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.Isolation
open Finset CrossRead LabelCover
open scoped Classical

noncomputable section


variable {K Y X : Type*} {F : K → Finset Y} {a b : ℕ}

def IsolatesSmall (F : K → Finset Y) (a : ℕ) :=
  ∀ S : Finset Y, S.Nonempty → S.card ≤ a → ∃ j, (S ∩ F j).card = 1

theorem success_card {S : Finset Y} {j : K} :
    Success (fun y => y ∈ S) F j ↔ (S ∩ F j).card = 1 := by
  rw [card_eq_one]
  constructor
  · rintro ⟨y,hy,hu⟩
    exact ⟨y,eq_singleton_iff_unique_mem.mpr
      ⟨mem_inter.mpr hy,fun z hz => hu z (mem_inter.mp hz)⟩⟩
  rintro ⟨y,he⟩
  obtain ⟨hy,hu⟩ := eq_singleton_iff_unique_mem.mp he
  exact ⟨y,mem_inter.mp hy,fun z hz => hu z (mem_inter.mpr hz)⟩

theorem Valid.small {R : X → Y → Prop} (hv : Valid R F)
    (h : ∀ S : Finset Y, S.card ≤ a → ∃ x, ∀ y, R x y ↔ y ∈ S) :
    IsolatesSmall F a := by
  intro S hs ha
  obtain ⟨x,hx⟩ := h S ha
  obtain ⟨y,hy⟩ := hs
  obtain ⟨j,hj⟩ := hv x ⟨y,(hx _).mpr hy⟩
  rw [show R x = (fun z => z ∈ S) by ext;exact hx _] at hj
  exact ⟨j,success_card.mp hj⟩

theorem IsolatesSmall.separates [Fintype K] (h : IsolatesSmall F a) (ha : 2 ≤ a) :
    Function.Injective (incident F) := by
  intro x y he
  have hc : ({x,y} : Finset Y).card ≤ 2 := (card_insert_le _ _).trans_eq (by simp)
  obtain ⟨j,hj⟩ := h {x,y} (by simp) (hc.trans ha)
  have hi : x ∈ F j ↔ y ∈ F j := by rw [← mem_incident,he,mem_incident]
  obtain ⟨z,⟨hz,hz'⟩,hu⟩ := success_card.mpr hj
  have hm : x ∈ F j := by
    rcases mem_insert.mp hz with rfl|hs
    · exact hz'
    · exact hi.mpr (mem_singleton.mp hs ▸ hz')
  exact (hu x ⟨by simp,hm⟩).trans (hu y ⟨by simp,hi.mp hm⟩).symm

end

end Mettapedia.Combinatorics.WitnessRigidity.Isolation
