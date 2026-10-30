import MettapediaFourColor.SimplicialSphericalPruning

/-!
# Maximal intrinsic pieces inherit their spherical embeddings

Repeated native triangle cuts locate any maximal separator-free induced
piece. Its spherical rotation is derived from the original embedding,
so an intrinsic piece-recognition theorem need only inspect degrees.
-/

namespace FourColor.SphericalAtomGeometry

open Mettapedia.GraphTheory.FourColor
open CliqueSeparatorColouring IntrinsicCliqueAtoms IntrinsicSphericalAssembly
open SimplicialSphericalPruning

noncomputable section
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false

theorem maximal_sphere {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (rotation : SimpleGraphDartRotation.Data G)
    (sphere : SphericalSixStarSupply.Sphere G rotation) (s : Finset V)
    (maximum : IsMaximalAtom G Finset.univ s) (large : 4 < s.card) :
    ∃ data : SimpleGraphDartRotation.Data (G.induce (s : Set V)),
      SphericalSixStarSupply.Sphere _ data := by
  by_cases whole : IsAtom G Finset.univ
  · have full := maximum.2.2 Finset.univ maximum.1 Finset.Subset.rfl whole
    subst s
    exact ⟨_,SphericalGraphIsomorphism.sphere (SphericalGraphIsomorphism.toUniv (G := G))
      rotation sphere⟩
  · obtain ⟨l,r,split⟩ := not_not.mp whole
    have shore := lies_in_one_shore G split maximum.1 maximum.2.1
    obtain ⟨left,right,split,inside⟩ : ∃ left right,
        Split G Finset.univ left right ∧ s ⊆ left := by
      rcases shore with a | b
      · exact ⟨l,r,split,a⟩
      · exact ⟨r,l,CliqueShoreGeometry.reverse_split G split,b⟩
    let cut := cut_of_split G rotation sphere split
    let H := G.induce (left : Set V)
    let target := restrictSet left s
    have image : target.map (inclusion G left).toEmbedding = s := restrict_image G inside
    have fullImage : Finset.univ.map (inclusion G left).toEmbedding = left := by
      ext v
      simp [inclusion]
    have maximumLeft : IsMaximalAtom G left s :=
      ⟨inside,maximum.2.1,fun t st tl ht => maximum.2.2 t st
        (Finset.Subset.trans tl split.left_subset) ht⟩
    have maximumTarget : IsMaximalAtom H Finset.univ target := by
      apply (CliqueAtomEmbeddings.maximal_map_iff (inclusion G left)).mp
      simpa only [image,fullImage] using maximumLeft
    have targetLarge : 4 < target.card := by
      have count := congrArg Finset.card image
      rw [Finset.card_map] at count
      omega
    obtain ⟨data,dataSphere⟩ := maximal_sphere H
      (InducedSphericalRotation.data G rotation left cut.outerLeft)
      cut.sphereLeft target maximumTarget targetLarge
    let copy : H.induce (target : Set _) ≃g G.induce (s : Set V) :=
      image ▸ IntrinsicPieceEmbeddings.inducedIso (inclusion G left) target
    exact ⟨_,SphericalGraphIsomorphism.sphere copy data dataSphere⟩
termination_by Fintype.card V
decreasing_by
  have cardinal : Fintype.card ↥(left : Set V) = left.card := by
    calc
      _ = Fintype.card ↥left := Fintype.card_congr (Equiv.refl _)
      _ = _ := Fintype.card_coe _
  change Fintype.card ↥(left : Set V) < Fintype.card V
  rw [cardinal]
  simpa only [Finset.card_univ] using split.left_strict

end
end FourColor.SphericalAtomGeometry
