import MettapediaFourColor.CappedBandRotation

/-!
# Spherical Euler balance of arbitrary capped bands

The two original disk Euler equations and their exact seam lengths
determine the new count. No planarity or Euler equation for the output
is assumed. Every band length uses the same two caps.
-/
namespace FourColor.CappedBand
open Equiv Equiv.Perm Mettapedia.GraphTheory.FourColor
open IndexedTriangularDisk CylinderDarts TriangularDiskDouble
open GoertzelV24FaceOrbitIncidence

noncomputable section
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false
attribute [-instance]
  GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype
variable {I : Type*} {V E : Bool → Type*}
  [Fintype I] [DecidableEq I]
  [∀ side, Fintype (V side)] [∀ side, DecidableEq (V side)]
  [∀ side, Fintype (E side)] [∀ side, DecidableEq (E side)]
  (c : Perm I) (R : ∀ side, RotationSystem (V side) (E side))
  (caps : ∀ side, Cap (R side) (capStep c side)) (k : ℕ)

theorem vertex_count : Fintype.card (Vertex k V I) =
    Fintype.card (V false)+Fintype.card (V true)+k*Fintype.card I := by
  simp only [Vertex,Fintype.card_sum,Fintype.card_sigma,Fintype.card_prod,
    Fintype.card_fin,Fintype.sum_bool]
  omega

theorem dart_count : Fintype.card (Dart (I := I) R k) =
    Fintype.card (Inner (R false))+Fintype.card (Inner (R true))+
      6*(k+1)*Fintype.card I := by
  simp only [Dart,BandDart,Band,Fintype.card_sum,Fintype.card_sigma,
    Fintype.card_prod,Fintype.card_fin,Fintype.card_bool,Fintype.sum_bool]
  ring

include caps in
theorem cap_balance (side : Bool) :
    Fintype.card (Inner (R side))+3*Fintype.card I+6 = 6*Fintype.card (V side) := by
  have oldEuler := (caps side).geometry.euler
  have oldEdges := (R side).card_darts_eq_twice_card_edges
  have oldFaces := original_face_balance (R side) (caps side).geometry.triangles
  have inner := inner_outer_count (R side)
  rw [outer_dart_count,(caps side).outer_count] at inner
  rw [(caps side).outer_count] at oldFaces
  have edges' : (Fintype.card (R side).D : ℤ) = 2*Fintype.card (E side) := by
    exact_mod_cast oldEdges
  have faces' : 3*(Fintype.card (OrbitFace (R side)) : ℤ)+Fintype.card I =
      Fintype.card (R side).D+3 := by exact_mod_cast oldFaces
  have inner' : (Fintype.card (Inner (R side)) : ℤ)+Fintype.card I =
      Fintype.card (R side).D := by exact_mod_cast inner
  have result : (Fintype.card (Inner (R side)) : ℤ)+3*Fintype.card I+6 =
      6*Fintype.card (V side) := by linarith
  exact_mod_cast result

include caps in
theorem dart_vertex_balance : Fintype.card (Dart (I := I) R k)+12 =
    6*Fintype.card (Vertex k V I) := by
  have left := cap_balance c R caps false
  have right := cap_balance c R caps true
  rw [dart_count,vertex_count]
  nlinarith

theorem native_triangles (root : I) (noFixed : ∀ i, c i ≠ i) :
    ∀ f : OrbitFace (system c R caps k root noFixed),
      (orbitFaceDarts (system c R caps k root noFixed) f).card = 3 := by
  apply EulerianDartGeometry.triangles_of_cube
  intro d
  simpa only [native_face] using face_cube c R caps k d

theorem euler (root : I) (noFixed : ∀ i, c i ≠ i) :
    (Fintype.card (Vertex k V I) : ℤ)-
      Fintype.card (raw c R caps k root noFixed).Edge+
      Fintype.card (OrbitFace (system c R caps k root noFixed)) = 2 := by
  have balance := dart_vertex_balance c R caps k
  have edges := (system c R caps k root noFixed).card_darts_eq_twice_card_edges
  have faces := sum_card_orbitFaceDarts_eq_card_darts (system c R caps k root noFixed)
  simp_rw [native_triangles c R caps k root noFixed] at faces
  simp only [Finset.sum_const,Finset.card_univ,smul_eq_mul] at faces
  change Fintype.card (Dart (I := I) R k) = 2*Fintype.card (raw c R caps k root noFixed).Edge
    at edges
  change Fintype.card (OrbitFace (system c R caps k root noFixed))*3 =
    Fintype.card (Dart (I := I) R k) at faces
  omega

end
end FourColor.CappedBand
