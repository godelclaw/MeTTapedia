import MettapediaFourColor.ActualDualRotation
import MettapediaFourColor.EulerianDartGeometry
import Mettapedia.GraphTheory.FourColor.GoertzelV24BridgelessFaceTwoSided

/-!
# Native triangular geometry of a spherical cubic dual

The dual keeps every original dart and edge. Its degree is exactly the
original facial length, and its triangular faces are the original cubic
stars. This adapter requires only geometry, with no colourability or
minimal-counterexample assumptions.
-/

namespace FourColor.CubicDualGeometry

open Mettapedia.GraphTheory.FourColor
open GoertzelV24FaceDualConnectedness GoertzelV24FaceOrbitIncidence
open GoertzelV24TwoEdgeCutMinimality GoertzelV24BridgelessFaceTwoSided
open GoertzelV24DualRotationSystem GoertzelV24OrbitFaceTwoSided EulerianSphere
open scoped BigOperators

noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  (R : RotationSystem V E) (two : OrbitFacesTwoSided R)

abbrev dual := rotationSystem R two

theorem degree_face (f : OrbitFace R) :
    degree (dual R two) f = (orbitFaceDarts R f).card := rfl

theorem degree_dart (d : R.D) :
    degree (dual R two) (dartOrbitFace R d) = (R.faceOrbit d).card := by
  rw [degree_face,orbitFaceDarts_dartOrbitFace_eq_faceOrbit]

theorem connected (cubic : R.IsCubic) (cyclic : VertexRotationCyclic R)
    (source : (rotationPrimalGraph R).Connected) :
    (rotationPrimalGraph (dual R two)).Connected := by
  let hom : (interiorDualGraph (orbitFaceBoundary R) Finset.univ) →g
      rotationPrimalGraph (dual R two) := {
    toFun := Subtype.val
    map_rel' := by
      intro a b adjacent
      exact (ActualDualRotation.dual_adj_iff R two).mpr adjacent }
  exact (orbitFaceInteriorDual_connected R cubic source cyclic).map hom
    (fun f => ⟨⟨f,Finset.mem_univ _⟩,rfl⟩)

theorem triangles (cubic : R.IsCubic) (cyclic : VertexRotationCyclic R) :
    ∀ f : OrbitFace (dual R two), (orbitFaceDarts (dual R two) f).card = 3 := by
  apply EulerianDartGeometry.triangles_of_cube
  intro d
  simp only [dual,rotationSystem_phi]
  exact (PhysicalForkCodeFaces.cubic3_of R cubic cyclic).cube d

theorem face_count (cubic : R.IsCubic) (cyclic : VertexRotationCyclic R) :
    Fintype.card (OrbitFace (dual R two)) = Fintype.card V := by
  have faces := sum_card_orbitFaceDarts_eq_card_darts (dual R two)
  simp_rw [triangles R two cubic cyclic] at faces
  simp only [Finset.sum_const,Finset.card_univ,smul_eq_mul] at faces
  have vertices := R.card_darts_eq_three_times_card_vertices cubic
  change Fintype.card (OrbitFace (dual R two)) * 3 = Fintype.card R.D at faces
  omega

/-- A native triangular sphere is produced from a cubic sphere without
changing any edge names or dart identities. -/
theorem geometry (data : BridgelessSphericalCubicMapData R) : Geometry (dual R two) where
  connected := connected R two data.spherical.cubic data.vertexRotationCyclic data.primalConnected
  cyclic := vertexRotationCyclic R two
  euler := by
    rw [face_count R two data.spherical.cubic data.vertexRotationCyclic]
    have h := data.spherical.euler
    change (Fintype.card (OrbitFace R) : ℤ) - Fintype.card E + Fintype.card V = 2
    linarith
  triangles := triangles R two data.spherical.cubic data.vertexRotationCyclic

end
end FourColor.CubicDualGeometry
