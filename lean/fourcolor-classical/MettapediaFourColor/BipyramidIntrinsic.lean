import MettapediaFourColor.BipyramidDegrees
import MettapediaFourColor.SphericalGraphIsomorphism
import MettapediaFourColor.SphericalCliqueSeparators

/-!
# Bipyramids are intrinsic pieces, not supplied decomposition leaves

With at least four rim vertices, no clique of size at most three separates
a bipyramid. An exclusive pole would force the entire rim into the seam;
otherwise both nonadjacent poles would lie in the seam clique. Thus the
even-rim family satisfies the intrinsic recognition predicate directly.
-/

namespace FourColor.BipyramidDarts

open Mettapedia.GraphTheory.FourColor
open GoertzelV24FaceDualConnectedness GoertzelV24RotationSystemPrimalGraphBacking
open CliqueSeparatorColouring IntrinsicCliqueAtoms IntrinsicEulerianPieces

noncomputable section
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false

variable {I : Type*} [Fintype I] [DecidableEq I] (c : Equiv.Perm I)
  (root : I) (noFixed : ∀ i, c i ≠ i)

theorem pole_adj (pole : Bool) (i : I) :
    (rotationPrimalGraph (system c root noFixed)).Adj (.inr pole) (.inl i) := by
  cases pole
  · exact ⟨(0,i),rfl,rfl⟩
  · exact ⟨(2,i),rfl,rfl⟩

theorem poles_not_adj (p q : Bool) :
    ¬ (rotationPrimalGraph (system c root noFixed)).Adj (.inr p) (.inr q) := by
  rintro ⟨⟨k,i⟩,first,second⟩
  change source c (k,i) = .inr p at first
  change source c (flip (k,i)) = .inr q at second
  fin_cases k <;> simp [source,flip] at first second

theorem atomic (size : 4 ≤ Fintype.card I) :
    IsAtom (rotationPrimalGraph (system c root noFixed)) Finset.univ := by
  let G := rotationPrimalGraph (system c root noFixed)
  have poleCannot {left right : Finset (Vertex I)} (split : Split G Finset.univ left right)
      (pole : Bool) (hl : Sum.inr pole ∈ left) (hr : Sum.inr pole ∉ right) : False := by
    have rimLeft (i : I) : Sum.inl i ∈ left :=
      SphericalCliqueSeparators.neighbour_stays G split hl hr (pole_adj c root noFixed pole i)
    obtain ⟨v,vr,vl⟩ := SphericalCliqueSeparators.exclusive_left G
      (CliqueShoreGeometry.reverse_split G split)
    rcases v with i | other
    · exact vl (rimLeft i)
    · have rimRight (i : I) : Sum.inl i ∈ right :=
        SphericalCliqueSeparators.neighbour_stays G
          (CliqueShoreGeometry.reverse_split G split) vr vl (pole_adj c root noFixed other i)
      let embed : I ↪ Vertex I := ⟨Sum.inl,Sum.inl_injective⟩
      have subset : Finset.univ.map embed ⊆ left ∩ right := by
        intro v hv
        obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp hv
        exact Finset.mem_inter.mpr ⟨rimLeft i,rimRight i⟩
      have count := Finset.card_le_card subset
      rw [Finset.card_map,Finset.card_univ] at count
      have small := split.small
      omega
  rintro ⟨left,right,split⟩
  have shared (pole : Bool) : Sum.inr pole ∈ left ∩ right := by
    have covered : Sum.inr pole ∈ left ∨ Sum.inr pole ∈ right := by
      rw [← Finset.mem_union,split.cover]
      exact Finset.mem_univ _
    rcases covered with hl | hr
    · exact Finset.mem_inter.mpr ⟨hl,by
        by_contra absent
        exact poleCannot split pole hl absent⟩
    · exact Finset.mem_inter.mpr ⟨by
        by_contra absent
        exact poleCannot (CliqueShoreGeometry.reverse_split G split) pole hr absent,hr⟩
  exact poles_not_adj c root noFixed false true
    (split.clique (shared false) (shared true) (by simp))

theorem recognized (rim : ∀ i j, c.SameCycle i j) (noTwo : ∀ i, c (c i) ≠ i)
    (size : 4 ≤ Fintype.card I) (even : Even (Fintype.card I)) :
    RecognizedPieces (rotationPrimalGraph (system c root noFixed)) Finset.univ := by
  let G := rotationPrimalGraph (system c root noFixed)
  change Recognized G (Base G) Finset.univ
  apply recognized_atomic G (Base G) (atomic c root noFixed size)
  apply SphericalGraphIsomorphism.base_univ
    (graphData (system c root noFixed) (simple c root noFixed noTwo))
    (simple_sphere c root noFixed rim noTwo)
  intro v
  rw [← SimpleSphericalBacking.degree _ (simple c root noFixed noTwo)]
  exact even_degrees c root noFixed even v

end
end FourColor.BipyramidDarts
