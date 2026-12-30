import Mettapedia.Combinatorics.WitnessRigidity.ArrayAssemblyEntries

/-!
# Plane rows simultaneously separate within groups and cover across groups
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.ArrayAssembly
open Finset
open scoped Classical

noncomputable section

open ArrayDesign ArrayPlane TwoFamilies

variable {G J I K : Type} {b r l n p d s m w u k t v : ℕ}

variable [Fintype J] [NeZero s] {H : Schedule G J b r l}

variable (D : Data H n s m w) {g h : G} {j : J} {i a : Fin n} {x : Pt s}


def Data.planes := (univ : Finset (J × Pt s)).image (fun p => D.row p.1 p.2)

theorem Data.plane_mem (j : J) (x : Pt s) : D.row j x ∈ D.planes :=
  mem_image.mpr ⟨(j,x),mem_univ _,rfl⟩

theorem Data.count : D.planes.card ≤ Fintype.card J*s^2 :=
  card_image_le.trans (by rw [card_univ,Fintype.card_prod,pt_card])

theorem Data.bound (hc : Capacity b r n s m w u) :
    ∀ A ∈ D.planes, A.card ≤ u := by
  intro A ha
  obtain ⟨p,_,rfl⟩ := mem_image.mp ha
  exact D.row_cap hc _ _

theorem Data.cross (hs : Good s b) (hn : g ≠ h) (i a : Fin n) :
    ∃ A ∈ D.planes, (g,i) ∈ A ∧ (h,a) ∈ A := by
  obtain ⟨j,⟨hg,hh⟩|⟨hh,hg⟩⟩ := H.meets _ _ hn
  · obtain ⟨x,hx⟩ := D.intersection hs hg hh hn i a
    exact ⟨_,D.plane_mem j x,hx⟩
  obtain ⟨x,hx,hy⟩ := D.intersection hs hh hg hn.symm a i
  exact ⟨_,D.plane_mem j x,hy,hx⟩

def Data.Distinct := ∀ g, Function.Injective (D.word g)

theorem Data.diff (hd : D.Distinct) (g : G) (hn : i ≠ a) :
    ∃ A ∈ D.planes, (g,i) ∈ A ∧ (g,a) ∉ A := by
  obtain ⟨⟨j,hj⟩,x,hx,hy⟩ := directed (hd g) hn
  have he : g ∈ H.outer j := (mem_filter.mp hj).2
  exact ⟨_,D.plane_mem j x,(D.outer_iff he).mpr hx,mt (D.outer_iff he).mp hy⟩

end

end Mettapedia.Combinatorics.WitnessRigidity.ArrayAssembly
