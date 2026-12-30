import Mettapedia.Combinatorics.WitnessRigidity.ArrayAssemblyRows

/-!
# Point membership for both column roles
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.ArrayAssembly
open Finset
open scoped Classical

noncomputable section

open ArrayDesign ArrayPlane TwoFamilies

variable {G J I K : Type} {b r l n p d s m w u k t v : ℕ}

variable [Fintype J] [NeZero s] {H : Schedule G J b r l}

variable (D : Data H n s m w) {g h : G} {j : J} {i a : Fin n} {x : Pt s}


def Data.line (hg : g ∈ H.core j) (i : Fin n) : Line s b :=
  (slopes H j ⟨g,hg⟩,D.label i)

def coordinate (hg : g ∈ H.outer j) : ↥(coords H g) :=
  ⟨j,mem_filter.mpr ⟨mem_univ _,hg⟩⟩

theorem Data.core_iff (hg : g ∈ H.core j) :
    (g,i) ∈ D.row j x ↔ D.line hg i ∈ trace b x := by
  rw [row,mem_union,coreRow,outerRow,layer_mem,layer_mem,trace_mem]
  constructor
  · rintro (⟨_,hi⟩|⟨hh,_⟩)
    · exact (mem_filter.mp hi).2.symm
    exact (disjoint_left.mp (H.disjoint j) hg hh).elim
  · exact fun hh => Or.inl ⟨hg,mem_filter.mpr ⟨mem_univ _,hh.symm⟩⟩

theorem Data.outer_iff (hg : g ∈ H.outer j) :
    (g,i) ∈ D.row j x ↔ x ∈ (D.word g i (coordinate hg)).val := by
  rw [row,mem_union,coreRow,outerRow,layer_mem,layer_mem]
  constructor
  · rintro (⟨hh,_⟩|⟨_,hi⟩)
    · exact (disjoint_left.mp (H.disjoint j) hh hg).elim
    exact (mem_filter.mp hi).2
  · exact fun hh => Or.inr ⟨hg,mem_filter.mpr ⟨mem_univ _,hh⟩⟩

theorem Data.intersection (hs : Good s b) (hg : g ∈ H.core j)
    (hh : h ∈ H.core j ∪ H.outer j) (hn : g ≠ h) (i a : Fin n) :
    ∃ x, (g,i) ∈ D.row j x ∧ (h,a) ∈ D.row j x := by
  rcases mem_union.mp hh with hc|ho
  · have he : (D.line hg i).1 ≠ (D.line hc a).1 :=
      fun he => hn (congrArg Subtype.val ((slopes H j).injective he))
    obtain ⟨x,hx,hy⟩ := hs.meet he
    exact ⟨x,(D.core_iff hg).mpr hx,(D.core_iff hc).mpr hy⟩
  obtain ⟨x,hx,hy⟩ := Piece.covers_all (D.word h a (coordinate ho)) (D.line hg i)
  exact ⟨x,(D.core_iff hg).mpr hy,(D.outer_iff ho).mpr hx⟩

end

end Mettapedia.Combinatorics.WitnessRigidity.ArrayAssembly
