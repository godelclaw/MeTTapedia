import MettapediaFourColor.SourceEarBoundaryUnbranched
import MettapediaFourColor.SourceEarRegionEdges
import MettapediaFourColor.SourceRegionFaceConnectivity
import MettapediaFourColor.SourceExteriorFaceConnectivity

/-!
# Both actual facial shores of the joint source-ear boundary are connected

The original region is a connected quotient fibre. Every internal edge
belongs to a pure source triangle, and the tight ear frontier has unique
exits. These independently supplied facts connect the pure-face graph.
Connected original exterior paths connect its full complementary graph.
-/
namespace FourColor.SourceEarFaceShores

open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open GoertzelV24FaceOrbitIncidence GoertzelV24FaceDualConnectedness
open GoertzelV24CubicSmallBoundaryCycle EulerianSphere NativeThreeFringeSupply

noncomputable section
attribute [local instance] Classical.propDecidable
attribute [-instance]
  GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype
set_option backward.isDefEq.respectTransparency false

variable {X V E : Type} [Fintype X] [DecidableEq X]
  [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  {G : SimpleGraph X} [DecidableRel G.Adj]
  (rotation : Data G) (sphere : SphericalSixStarSupply.Sphere G rotation)
  (originalDegrees : ∀ v, G.degree v = 5 ∨ G.degree v = 6)
  (R : RotationSystem.{0, 0, 0} V E) (core : V)
  (degrees : ∀ v, v ≠ core → degree R v = 3 ∨ degree R v = 5 ∨ degree R v = 6)
  (q : X → V) (A : OriginalLowOddAncestry.Data G R core)
  (readback : ∀ v, v ≠ core → q (A.vertex v) = v)
  (F : NativeEarBatch.Form R (threes R core))
  (geometry : Geometry R) (simple : NativeSimpleCore.Simple R)
  (onto : Function.Surjective q) (observed : G.map q = rotationPrimalGraph R)
  (single : SourceConnectedFibres.SingleCore q core)
  (fibres : SourceConnectedFibres.Connected G q)
  (near : ∀ v ∈ threes R core, (rotationPrimalGraph R).Adj core v)
  (independent : ∀ u ∈ threes R core, ∀ v ∈ threes R core,
    ¬ (rotationPrimalGraph R).Adj u v)
  (full : (NativeCoreParity.oddOutside R core).card = 12)
  (coreDegree : degree R core = 2 * (threes R core).card + 6)

local notation "kept" => SourceJointEarColouring.core_kept R core
local notation "P" => SourceJointEarAbsorption.project R (threes R core) F core kept
local notation "c" => SourceJointEarAbsorption.marker R (threes R core) F core kept
local notation "side" => fun x : X => (P ∘ q) x = c
local notation "faces" => SourceRegionEuler.faces rotation side
local notation "H" => NativeTriangularDual.graph rotation sphere

include sphere originalDegrees degrees readback geometry simple onto observed single fibres
  near independent full coreDegree in
theorem covered (u v : X) (first : side u) (second : side v) (edge : G.Adj u v) :
    dartOrbitFace rotation.toRotationSystem (⟨(u,v),edge⟩ : G.Dart) ∈ faces ∨
      dartOrbitFace rotation.toRotationSystem (⟨(v,u),edge.symm⟩ : G.Dart) ∈ faces := by
  obtain ⟨face,selected,onEdge⟩ := SourceEarRegionEdges.covered rotation sphere originalDegrees
    R core degrees q A readback F geometry simple onto observed single fibres near independent
    full coreDegree u v first second edge
  obtain ⟨d,onFace,same⟩ := (mem_orbitFaceBoundary_iff rotation.toRotationSystem face
    (⟨s(u,v),edge⟩ : G.edgeSet)).mp onEdge
  have equal : d.edge = (⟨(u,v),edge⟩ : G.Dart).edge := congrArg Subtype.val same
  have label := (mem_orbitFaceDarts_iff rotation.toRotationSystem face d).mp onFace
  have member : dartOrbitFace rotation.toRotationSystem d ∈ faces := label ▸ selected
  rcases (SimpleGraph.dart_edge_eq_iff d (⟨(u,v),edge⟩ : G.Dart)).mp equal with same | same
  · rw [same] at member
    exact Or.inl member
  · rw [same] at member
    exact Or.inr member

include sphere originalDegrees degrees readback geometry simple onto observed single fibres
  near independent full coreDegree in
theorem supplied (positive : (threes R core).Nonempty) :
    ((H).induce (faces : Set _)).Connected ∧ ((H).induce {f | f ∉ faces}).Connected := by
  have three : ∀ v ∈ threes R core, degree R v = 3 := fun _ member =>
    (Finset.mem_filter.mp member).2.2
  have graph := SourceJointEarAbsorption.source_graph R (threes R core) F core kept geometry
    three near G q observed
  have connectedFibres := SourceJointEarAbsorption.source_fibres R (threes R core) F core kept
    near G q observed fibres
  have surjective := (SourceJointEarAbsorption.onto R (threes R core) F core kept).comp onto
  have shores := NativeSourceConnectedShore.both F.map F.geometry G (P ∘ q) graph surjective
    connectedFibres c
  have boundary := SourceEarBoundaryUnbranched.supplied rotation sphere originalDegrees R core
    degrees q A readback F geometry simple onto observed single fibres near independent
    full coreDegree
  have preconnected := SourceRegionFaceConnectivity.preconnected rotation sphere side shores.1
    boundary.1 (covered rotation sphere originalDegrees R core degrees q A readback F geometry
      simple onto observed single fibres near independent full coreDegree)
  have count := SourceEarBoundaryNormal.exact_boundary rotation sphere originalDegrees R core
    degrees q A readback F geometry simple onto observed single fibres near independent
    full coreDegree
  have exits := SourceFaceFrontier.exits_card rotation sphere
    (NativeFiveSixDual.low originalDegrees) faces
  have nonempty : (SourceFaceFrontier.exits rotation faces).Nonempty :=
    Finset.card_pos.mp (by have few := Finset.card_pos.mpr positive; omega)
  obtain ⟨d,member⟩ := nonempty
  have selected := (Finset.mem_filter.mp member).2.1
  let : Nonempty {f : OrbitFace rotation.toRotationSystem // f ∈ faces} :=
    ⟨⟨dartOrbitFace rotation.toRotationSystem d,selected⟩⟩
  exact ⟨⟨preconnected⟩,SourceExteriorFaceConnectivity.connected rotation sphere side shores.2⟩

end
end FourColor.SourceEarFaceShores
