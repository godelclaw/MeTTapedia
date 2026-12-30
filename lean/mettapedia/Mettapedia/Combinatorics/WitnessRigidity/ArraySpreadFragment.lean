import Mettapedia.Combinatorics.WitnessRigidity.ArraySpreadForce

/-!
# Fragments relative to the observations already covered
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.ArraySpread
open Finset Module
open scoped Classical

noncomputable section

variable {I J K : Type} {S T U V W X Y : Finset J} {i j : I} {x y : J}
variable {d n m t k r a b h l q p u v s : ℕ} {G H A B : Finset I} {Z F : I → Finset J}


structure Residual (G : Finset I) (Z : I → Finset J)
    (A : Finset I) (F : I → Finset J) (U : Finset J) (k : ℕ) : Prop where
  active : A ⊆ G
  sub : ∀ i ∈ A, F i ⊆ Z i
  rank : ∀ i ∈ A, (F i).card ≤ k
  covers : ∀ i ∈ A, ∃ j ∈ G, Z j ⊆ U ∪ F i

theorem initial (hr : ∀ i ∈ G, (Z i).card ≤ k) : Residual G Z G Z ∅ k :=
  ⟨Subset.refl _,fun _ _ => Subset.refl _,hr,fun i hi => ⟨i,hi,subset_union_right⟩⟩

def Fits (A : Finset I) (F : I → Finset J) (W : Finset J) :=
  ∃ i ∈ A, F i ⊆ W

def pick (A : Finset I) (F : I → Finset J) (W : Finset J) :=
  if h : Fits A F W then F h.choose else ∅

theorem pick_spec (h : Fits A F W) : ∃ i ∈ A, pick A F W = F i ∧ F i ⊆ W :=
  ⟨_,h.choose_spec.1,by simp [pick,h],h.choose_spec.2⟩

theorem Residual.pick_le (h : Residual G Z A F U k) (W : Finset J) :
    (pick A F W).card ≤ k := by
  by_cases hh : Fits A F W
  · obtain ⟨i,hi,he,_⟩ := pick_spec hh
    rw [he]
    exact h.rank i hi
  simp [pick,hh]

def shrink (A : Finset I) (F : I → Finset J) (W : Finset J) (i : I) :=
  pick A F (F i ∪ W) \ W

def keep (A : Finset I) (F : I → Finset J) (W : Finset J) (k : ℕ) :=
  A.filter fun i => (shrink A F W i).card ≤ k/2

theorem shrink_sub (hi : i ∈ A) : shrink A F W i ⊆ F i := by
  obtain ⟨j,_,he,hs⟩ := pick_spec (show Fits A F (F i ∪ W) from ⟨i,hi,subset_union_left⟩)
  intro x hx
  obtain ⟨hh,hn⟩ := mem_sdiff.mp hx
  rw [he] at hh
  exact (mem_union.mp (hs hh)).resolve_right hn

theorem Residual.advance (h : Residual G Z A F U k) (W : Finset J) :
    Residual G Z (keep A F W k) (shrink A F W) (U ∪ W) (k/2) := by
  refine ⟨(filter_subset ..).trans h.active,fun i hi => ?_,
    fun i hi => (mem_filter.mp hi).2,?_⟩
  · have hh := (mem_filter.mp hi).1
    exact (shrink_sub hh).trans (h.sub i hh)
  intro i hi
  obtain ⟨j,hj,he,_⟩ := pick_spec
    (show Fits A F (F i ∪ W) from ⟨i,(mem_filter.mp hi).1,subset_union_left⟩)
  obtain ⟨a,ha,hs⟩ := h.covers j hj
  refine ⟨a,ha,hs.trans ?_⟩
  rw [shrink,he]
  intro x hx
  by_cases hw : x ∈ W
  · exact mem_union_left _ (mem_union_right _ hw)
  rcases mem_union.mp hx with hx|hx
  · exact mem_union_left _ (mem_union_left _ hx)
  exact mem_union_right _ (mem_sdiff.mpr ⟨hx,hw⟩)

end

end Mettapedia.Combinatorics.WitnessRigidity.ArraySpread
