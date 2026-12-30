import Mettapedia.Combinatorics.WitnessRigidity.VertexCurveGraphRate

/-!
# Minimal separating coordinates of a nonempty binary affine family
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.VertexCurve
open Finset Trigger Trigger.Filters
open scoped Classical

noncomputable section

open scoped symmDiff
variable {I : Type} {S T E : Finset I} {i j : I} {F G : Finset (Finset I)} {R Y B D P : Finset I} {k n : ℕ}

variable {J K : Finset I}

variable {Z U V W : Finset I}

variable {l r : ℕ}

variable {X A C : Finset I}


structure Coset (S : Finset I) (G : Finset (Finset I)) : Prop where
  sub : G ⊆ S.powerset
  nonempty : G.Nonempty
  add : ∀ {A B C}, A ∈ G → B ∈ G → C ∈ G → A ∆ B ∆ C ∈ G

def separates (G : Finset (Finset I)) (R : Finset I) :=
  ∀ A ∈ G, ∀ B ∈ G, A ∩ R = B ∩ R → A = B

theorem minimal_sep (hf : F ⊆ S.powerset) :
    ∃ R ⊆ S, separates F R ∧
      ∀ i ∈ R, ∃ A ∈ F, ∃ B ∈ F, (A ∆ B) ∩ R = {i} := by
  let V := S.powerset.filter (separates F)
  have he : V.Nonempty := by
    refine ⟨S,mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl _),fun A ha B hb hu => ?_⟩⟩
    rwa [inter_eq_left.mpr (mem_powerset.mp (hf ha)),
      inter_eq_left.mpr (mem_powerset.mp (hf hb))] at hu
  obtain ⟨R,hr,hm⟩ := exists_min_image V card he
  obtain ⟨hr,hh⟩ := mem_filter.mp hr
  have hs := mem_powerset.mp hr
  refine ⟨_,hs,hh,fun i hi => ?_⟩
  have hn : ¬ separates F (R.erase i) := by
    intro ht
    have := hm _ (mem_filter.mpr ⟨mem_powerset.mpr ((erase_subset _ _).trans hs),ht⟩)
    exact (card_erase_lt_of_mem hi).not_ge this
  unfold separates at hn
  push Not at hn
  obtain ⟨A,ha,B,hb,he,hne⟩ := hn
  have hw : A ∩ R ≠ B ∩ R := fun h => hne (hh A ha B hb h)
  have he' : ∀ j, (j ∈ A ∧ j ≠ i ∧ j ∈ R) ↔ (j ∈ B ∧ j ≠ i ∧ j ∈ R) := by
    intro j
    simpa only [mem_inter,mem_erase] using Finset.ext_iff.mp he j
  have hv : ¬ (i ∈ A ↔ i ∈ B) := by
    intro h
    apply hw
    ext j
    simp only [mem_inter]
    grind
  refine ⟨_,ha,_,hb,?_⟩
  ext j
  simp only [mem_inter,mem_symmDiff,mem_singleton]
  grind

end

end Mettapedia.Combinatorics.WitnessRigidity.VertexCurve
