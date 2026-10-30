import MettapediaFourColor.SelectedFaceInsertions

/-!
# Actual degree of an inserted triangular apex

The three incident edges are indexed bijectively by the three actual
face darts. This proves that the inserted graph has an odd-degree vertex,
so the mixed consumers genuinely require separator composition.
-/

namespace FourColor.InsertedApexDegree

open Mettapedia.GraphTheory.FourColor
open GoertzelV24FaceOrbitIncidence GoertzelV24StellarRotationSystem
open GoertzelV24StellarSubdivision
open SelectedFaceInsertions

noncomputable section
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
  (rotation : SimpleGraphDartRotation.Data G)

theorem degree (sphere : SphericalSixStarSupply.Sphere G rotation)
    (chosen : Finset (OrbitFace rotation.toRotationSystem))
    (f : OrbitFace rotation.toRotationSystem) (member : f ∈ chosen) :
    (graph G rotation chosen).degree ⟨Sum.inr f,new_member G rotation chosen member⟩ = 3 := by
  let R := rotation.toRotationSystem
  let apex : ↥(↑(vertices G rotation chosen) : Set (StellarVertex rotation.toRotationSystem)) :=
    ⟨Sum.inr f,new_member G rotation chosen member⟩
  let boundary (d : ↥(orbitFaceDarts R f)) : ↥(↑(vertices G rotation chosen) : Set (StellarVertex rotation.toRotationSystem)) :=
    ⟨Sum.inl (R.vertOf (R.alpha d.val)),old_member G rotation chosen _⟩
  have injective : Function.Injective boundary := by
    intro a b same
    apply Subtype.ext
    apply TriangularFaceVertices.target_injective R (EulerianSphere.ofSimple rotation sphere)
    · exact ((mem_orbitFaceDarts_iff R f a.val).mp a.2).trans
        ((mem_orbitFaceDarts_iff R f b.val).mp b.2).symm
    · exact Sum.inl_injective (congrArg Subtype.val same)
  have equality : (graph G rotation chosen).neighborFinset apex = Finset.univ.image boundary := by
    ext w
    rw [SimpleGraph.mem_neighborFinset]
    constructor
    · rintro ⟨d,first,second⟩
      change (SphericalStellation.native G rotation).vertOf d = Sum.inr f at first
      change (SphericalStellation.native G rotation).vertOf
        ((SphericalStellation.native G rotation).alpha d) = w.val at second
      rcases d with d | d | d <;>
        simp only [SphericalStellation.native,rotationSystem_vertOf,rotationSystem_alpha,
          stellarFlip_old,stellarFlip_apex,stellarFlip_rim,
          stellarVertOf_old,stellarVertOf_apex,stellarVertOf_rim,
          Sum.inl.injEq,Sum.inr.injEq,reduceCtorEq] at first second
      refine Finset.mem_image.mpr ⟨⟨d,(mem_orbitFaceDarts_iff R f d).mpr first⟩,
        Finset.mem_univ _,Subtype.ext second⟩
    · intro adjacent
      obtain ⟨d,_,rfl⟩ := Finset.mem_image.mp adjacent
      refine ⟨rim d.val,?_,rfl⟩
      exact congrArg Sum.inr ((mem_orbitFaceDarts_iff R f d.val).mp d.2)
  change (graph G rotation chosen).degree apex = 3
  rw [← SimpleGraph.card_neighborFinset_eq_degree,equality,
    Finset.card_image_of_injective _ injective,Finset.card_univ,Fintype.card_coe]
  exact sphere.triangles f

end
end FourColor.InsertedApexDegree
