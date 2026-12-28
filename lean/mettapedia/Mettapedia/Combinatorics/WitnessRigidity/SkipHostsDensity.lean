import Mettapedia.Combinatorics.WitnessRigidity.SkipHostsExpectation

/-!
# Counting simple edges after forgetting port labels
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.SkipHosts
open Finset CrossMass CrossRead SkipLaw SkipTrace SkipEdge SkipMask SkipSparse SkipLoad SkipProgram
open scoped Classical

variable {V A : Type*}

noncomputable section


variable [Fintype V] {σ : Wiring V} {U : Finset (Vertex V)} {s k : ℕ}

def uniqueSlots (σ : Wiring V) :=
  univ \ (collisions σ).image Prod.fst

theorem unique_arc (σ : Wiring V) : Set.InjOn (arc σ) (uniqueSlots σ) := by
  rintro ⟨v,j⟩ h₁ ⟨w,i⟩ _ he
  simp [arc] at he
  obtain ⟨rfl,h⟩ := he
  by_contra hn
  apply (mem_sdiff.mp h₁).2
  exact mem_image.mpr ⟨((v,j),i),mem_filter.mpr ⟨mem_univ _,
    mem_filter.mpr ⟨mem_univ _,hn,h⟩⟩,rfl⟩

theorem dense (hh : σ ∉ thin V) :
    9998 * Fintype.card (Vertex V) ≤ 100 * (arcs (adj σ)).card := by
  have he : 100 * (collisions σ).card ≤ Fintype.card V := by
    by_contra! h
    exact hh (mem_filter.mpr ⟨mem_univ _,h⟩)
  have hc : (uniqueSlots σ).card ≤ (univ.image (arc σ)).card := by
    rw [← card_image_of_injOn (unique_arc σ)]
    exact card_le_card (image_mono (arc σ) (subset_univ (uniqueSlots σ)))
  have hi := card_image_le (s := collisions σ) (f := Prod.fst)
  rw [uniqueSlots,card_sdiff_of_subset (subset_univ _),card_univ] at hc
  have hd := dense_arcs σ
  rw [Fintype.card_sum]
  rw [Fintype.card_prod,Fintype.card_fin] at hc
  omega

end

end Mettapedia.Combinatorics.WitnessRigidity.SkipHosts
