import MettapediaFourColor.FiniteBipyramid
import MettapediaFourColor.InsertedApexDegree

/-!
# Branching and nested spherical assemblies of unbounded size

Even bipyramids provide nontrivial Eulerian atoms. Simultaneous insertion
into every face gives a branching family; repeated insertion into a face
incident with the newest vertex gives nested assemblies of arbitrary
depth. Every instance has a derived spherical embedding, intrinsic piece
recognition and an unconditional four-colouring.
-/

namespace FourColor.IntrinsicAssemblyConsumers

open Mettapedia.GraphTheory.FourColor
open GoertzelV24FaceOrbitIncidence
open IntrinsicEulerianPieces

noncomputable section
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false

/-- A concrete input together with proved geometric and recognition facts.
This bundle is used only to construct consumers of the intrinsic theorem. -/
structure PieceSphere where
  Vertex : Type
  [finite : Fintype Vertex]
  [decEq : DecidableEq Vertex]
  graph : SimpleGraph Vertex
  rotation : SimpleGraphDartRotation.Data graph
  sphere : SphericalSixStarSupply.Sphere graph rotation
  recognized : RecognizedPieces graph Finset.univ
  large : 4 ≤ Fintype.card Vertex
  point : Vertex

attribute [instance] PieceSphere.finite PieceSphere.decEq

def initial (k : ℕ) : PieceSphere where
  Vertex := BipyramidDarts.Vertex (Fin ((2*k+1)+3))
  graph := FiniteBipyramid.graph (2*k+1)
  rotation := FiniteBipyramid.rotation (2*k+1)
  sphere := FiniteBipyramid.sphere (2*k+1)
  recognized := FiniteBipyramid.even_recognized k
  large := by rw [FiniteBipyramid.vertices]; omega
  point := Sum.inr false

def insertFaces (X : PieceSphere)
    (chosen : Finset (OrbitFace X.rotation.toRotationSystem))
    (f : OrbitFace X.rotation.toRotationSystem) (member : f ∈ chosen) : PieceSphere where
  Vertex := ↥(↑(SelectedFaceInsertions.vertices X.graph X.rotation chosen) : Set (GoertzelV24StellarRotationSystem.StellarVertex X.rotation.toRotationSystem))
  graph := SelectedFaceInsertions.graph X.graph X.rotation chosen
  rotation := SelectedFaceInsertions.data X.graph X.rotation X.sphere X.large chosen
  sphere := SelectedFaceInsertions.sphere X.graph X.rotation X.sphere X.large chosen
  recognized := SelectedFaceInsertions.recognized X.graph X.rotation X.sphere X.recognized chosen
  large := by
    rw [SelectedFaceInsertions.carrier_count]
    exact X.large.trans (Nat.le_add_right _ _)
  point := ⟨Sum.inr f,SelectedFaceInsertions.new_member X.graph X.rotation chosen member⟩

theorem insert_count (X : PieceSphere)
    (chosen : Finset (OrbitFace X.rotation.toRotationSystem))
    (f : OrbitFace X.rotation.toRotationSystem) (member : f ∈ chosen) :
    Fintype.card (insertFaces X chosen f member).Vertex = Fintype.card X.Vertex + chosen.card :=
  SelectedFaceInsertions.carrier_count X.graph X.rotation chosen

def incident (X : PieceSphere) : X.rotation.toRotationSystem.D :=
  (EulerianSphere.vertex_surjective X.rotation.toRotationSystem
    (EulerianSphere.ofSimple X.rotation X.sphere) X.point).choose

theorem incident_source (X : PieceSphere) : X.rotation.toRotationSystem.vertOf (incident X) = X.point :=
  (EulerianSphere.vertex_surjective X.rotation.toRotationSystem
    (EulerianSphere.ofSimple X.rotation X.sphere) X.point).choose_spec

def towardPoint (X : PieceSphere) := X.rotation.toRotationSystem.alpha (incident X)

def pointFace (X : PieceSphere) := dartOrbitFace X.rotation.toRotationSystem (towardPoint X)

def grow (X : PieceSphere) : PieceSphere :=
  insertFaces X {pointFace X} (pointFace X) (Finset.mem_singleton_self _)

theorem grow_count (X : PieceSphere) : Fintype.card (grow X).Vertex = Fintype.card X.Vertex + 1 := by
  rw [grow,insert_count,Finset.card_singleton]

/-- Consecutive insertions are linked by an actual edge to the previous
new vertex. The next chosen face is incident with that vertex. -/
theorem grow_link (X : PieceSphere) :
    (grow X).graph.Adj (grow X).point
      ⟨Sum.inl X.point,SelectedFaceInsertions.old_member X.graph X.rotation {pointFace X} X.point⟩ := by
  have edge := SelectedFaceInsertions.new_edge X.graph X.rotation {pointFace X}
    (towardPoint X) (Finset.mem_singleton_self _)
  have target : X.rotation.toRotationSystem.vertOf
      (X.rotation.toRotationSystem.alpha (towardPoint X)) = X.point := by
    rw [towardPoint,X.rotation.toRotationSystem.alpha_involutive,incident_source]
  change (SphericalStellation.graph X.graph X.rotation).Adj
    (Sum.inr (pointFace X)) (Sum.inl X.point)
  change (SphericalStellation.graph X.graph X.rotation).Adj
    (Sum.inr (pointFace X))
    (Sum.inl (X.rotation.toRotationSystem.vertOf (X.rotation.toRotationSystem.alpha (towardPoint X)))) at edge
  simpa only [target] using edge

def nested : ℕ → PieceSphere
  | 0 => initial 0
  | n+1 => grow (nested n)

theorem nested_count (n : ℕ) : Fintype.card (nested n).Vertex = 6+n := by
  induction n with
  | zero => exact FiniteBipyramid.vertices 1
  | succ n ih => rw [nested,grow_count,ih]; omega

def branched (k : ℕ) : PieceSphere :=
  insertFaces (initial k) Finset.univ (pointFace (initial k)) (Finset.mem_univ _)

theorem face_count (X : PieceSphere) :
    Fintype.card (OrbitFace X.rotation.toRotationSystem) + 4 = 2 * Fintype.card X.Vertex := by
  have euler := SphericalTriangleCuts.doubled_euler X.graph X.rotation X.sphere.euler
  have faces := EulerianSphere.dart_count X.rotation.toRotationSystem
    (EulerianSphere.ofSimple X.rotation X.sphere)
  change Fintype.card X.graph.Dart = 3 * Fintype.card (OrbitFace X.rotation.toRotationSystem) at faces
  omega

theorem branched_count (k : ℕ) : Fintype.card (branched k).Vertex = 6*k+14 := by
  rw [branched,insert_count,Finset.card_univ]
  have old : Fintype.card (initial k).Vertex = 2*k+6 := by
    change Fintype.card (BipyramidDarts.Vertex (Fin ((2*k+1)+3))) = _
    rw [FiniteBipyramid.vertices]
  have faces := face_count (initial k)
  omega

theorem nested_colourable (n : ℕ) : (nested n).graph.Colorable 4 :=
  IntrinsicEulerianPieces.four_colourable _ (nested n).recognized

theorem branched_colourable (k : ℕ) : (branched k).graph.Colorable 4 :=
  IntrinsicEulerianPieces.four_colourable _ (branched k).recognized

theorem inserted_degree (X : PieceSphere)
    (chosen : Finset (OrbitFace X.rotation.toRotationSystem))
    (f : OrbitFace X.rotation.toRotationSystem) (member : f ∈ chosen) :
    (insertFaces X chosen f member).graph.degree (insertFaces X chosen f member).point = 3 :=
  InsertedApexDegree.degree X.graph X.rotation X.sphere chosen f member

theorem not_base (X : PieceSphere) (large : 4 < Fintype.card X.Vertex)
    (odd : X.graph.degree X.point = 3) : ¬ Base X.graph Finset.univ := by
  rintro (small | ⟨_,_,even⟩)
  · simp only [Finset.card_univ] at small
    omega
  · have parity := SphericalGraphIsomorphism.even
      (SphericalGraphIsomorphism.toUniv (G := X.graph)).symm even X.point
    rw [odd] at parity
    exact (by decide : ¬ Even 3) parity

theorem nested_cut (n : ℕ) : ∃ left right,
    Nonempty (IntrinsicSphericalAssembly.NativeCut (nested (n+1)).graph
      (nested (n+1)).rotation left right) ∧
    RecognizedPieces (nested (n+1)).graph left ∧ RecognizedPieces (nested (n+1)).graph right := by
  apply IntrinsicSphericalAssembly.supplied_cut _ _ (nested (n+1)).sphere (nested (n+1)).recognized
  apply not_base
  · rw [nested_count]
    omega
  · exact inserted_degree (nested n) {pointFace (nested n)} (pointFace (nested n))
      (Finset.mem_singleton_self _)

theorem branched_cut (k : ℕ) : ∃ left right,
    Nonempty (IntrinsicSphericalAssembly.NativeCut (branched k).graph
      (branched k).rotation left right) ∧
    RecognizedPieces (branched k).graph left ∧ RecognizedPieces (branched k).graph right := by
  apply IntrinsicSphericalAssembly.supplied_cut _ _ (branched k).sphere (branched k).recognized
  apply not_base
  · rw [branched_count]
    omega
  · exact inserted_degree (initial k) Finset.univ (pointFace (initial k)) (Finset.mem_univ _)

end
end FourColor.IntrinsicAssemblyConsumers
