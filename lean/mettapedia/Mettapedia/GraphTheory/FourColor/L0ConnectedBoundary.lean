import Mettapedia.GraphTheory.FourColor.L0NativeShoreGeometry

/-! # The boundary order of a connected L₀ exterior

A connected exterior sewn to the literal path in a spherical cubic map
has the opposite cyclic return. Euler's inequality on that same exterior
supplies the conclusion without a lower face bound or three-connectivity
of the smaller map.
-/

namespace Mettapedia.GraphTheory.FourColor.L0ConnectedBoundary

open Equiv Equiv.Perm
open L0ShoreBoundary FullereneL0Geometry
open GoertzelV24OpenTangleComposition GoertzelV24OpenTangleComposition.OpenTangleData
open GoertzelV24CompositeSeamMultigraph GoertzelV24BoundaryEssentialGluing
open GoertzelV24BoundaryEssentialGluing.Multigraph OpenTangleVertexSeparation
open GoertzelV24TwoEdgeCutMinimality GoertzelV24CompositeSeamCubic
open OpenTangleEulerPresentation OpenTangleReplacementClass
open OpenTangleVertexReflection
open GoertzelV24CanonicalHubCyclicity
open GoertzelV24PermutationOrbitSurgery GoertzelV24MapEulerBound
open OpenTangleReplacementEuler

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

variable {V I L : Type} [Fintype V] [Fintype I] [Fintype L]
  [DecidableEq V] [DecidableEq I] [DecidableEq L]
  (outside : OpenTangleData V I L) (seam : L ≃ Fin 6)

theorem reversed_return (connected : (sideMultigraph outside).Connected)
    (sphere : BridgelessSphericalCubicMapData (outside.composeRotationSystem tree seam)) :
    shoreReturn outside seam = cycle⁻¹ := by
  classical
  letI : Subsingleton (ShoreComponents outside) := ⟨by
    intro a b
    obtain ⟨u,rfl⟩ := Quotient.exists_rep a
    obtain ⟨v,rfl⟩ := Quotient.exists_rep b
    exact Quotient.sound (connected u v)⟩
  letI : Unique (ShoreComponents outside) :=
    ⟨⟨Quotient.mk _ (outside.boundaryVert (seam.symm 0))⟩,fun _ => Subsingleton.elim _ _⟩
  letI : Fintype (ShoreComponents outside) := Fintype.ofFinite _
  have one : Nat.card (ShoreComponents outside) = 1 := by
    rw [Nat.card_eq_fintype_card]
    exact Fintype.card_unique
  have rotation := exterior_rotationCyclic outside tree seam sphere.vertexRotationCyclic
  have surjective := vertOf_surjective_of_openIsCubic outside
    (exterior_isCubic outside tree seam sphere.spherical.cubic)
  have mass := defect_nonneg outside rotation surjective
  change 0 ≤ 4*(Nat.card (ShoreComponents outside) : Int)-eulerMass outside at mass
  rw [one,spherical_mass outside seam sphere.spherical.euler] at mass
  have positive : 0 < orbitCount (shoreReturn outside seam) :=
    Fintype.card_pos_iff.mpr ⟨Quotient.mk _ (0 : Fin 6)⟩
  have bound : orbitCount (cycle * shoreReturn outside seam) ≤ 6 := by
    unfold orbitCount
    rw [← Nat.card_eq_fintype_card]
    simpa only [← Nat.card_eq_fintype_card,Nat.card_fin] using
      Fintype.card_quotient_le (SameCycle.setoid (cycle * shoreReturn outside seam))
  have full : orbitCount (cycle * shoreReturn outside seam) = 6 := by omega
  obtain ⟨edges,_,_,product,length⟩ :=
    Mettapedia.GraphTheory.PermSwapDecomposition.exists_swapProduct_eq
      (cycle * shoreReturn outside seam)
  have empty : edges=[] := List.length_eq_zero_iff.mp (by simp_all)
  have identity : cycle * shoreReturn outside seam = 1 := by
    simpa only [empty,swapProduct] using product.symm
  exact eq_inv_of_mul_eq_one_right identity

end
end Mettapedia.GraphTheory.FourColor.L0ConnectedBoundary
