import MettapediaFourColor.SourceEarBoundaryNormal

/-!
# Every absorbed source edge meets an actual internal triangle

The exact joint ear boundary exhausts the original induced edge count.
Thus there are no internal edges invisible to the selected original
triangles, including at possible cut vertices of the absorbed region.
This is a geometric property of the entire joint region, not a chosen
boundary colouring or a simple-contour assumption.
-/
namespace FourColor.SourceEarRegionEdges

open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open GoertzelV24FaceOrbitIncidence GoertzelV24FaceDualConnectedness
open GoertzelV24CubicSmallBoundaryCycle EulerianSphere NativeThreeFringeSupply
open GoertzelV24PlanarBondBoundaryOrder GoertzelV24RotationVertexCutProfile
open NativeTriangularDual GoertzelV24DeletedRegionEuler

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

local notation "kept" => SourceJointEarColouring.core_kept R core
local notation "P" => SourceJointEarAbsorption.project R (threes R core) F core kept
local notation "c" => SourceJointEarAbsorption.marker R (threes R core) F core kept
local notation "side" => fun x : X => (P ∘ q) x = c
local notation "faces" => SourceRegionEuler.faces rotation side
local notation "N" => native rotation sphere
local notation "H" => graph rotation sphere
local instance dualAdj : DecidableRel (H).Adj := Classical.decRel _

variable (near : ∀ v ∈ threes R core, (rotationPrimalGraph R).Adj core v)
  (independent : ∀ u ∈ threes R core, ∀ v ∈ threes R core,
    ¬ (rotationPrimalGraph R).Adj u v)
  (full : (NativeCoreParity.oddOutside R core).card = 12)
  (coreDegree : degree R core = 2 * (threes R core).card + 6)

include sphere originalDegrees degrees readback geometry simple onto observed single fibres
  near independent full coreDegree in
theorem count : (vertexSetRegionEdges N faces).card =
    Nat.card (G.induce {v | side v}).edgeSet := by
  have exactCount := SourceEarBoundaryNormal.exact_boundary rotation sphere originalDegrees
    R core degrees q A readback F geometry simple onto observed single fibres near independent
    full coreDegree
  have three : ∀ v ∈ threes R core, degree R v = 3 := fun _ member =>
    (Finset.mem_filter.mp member).2.2
  have ontoNew := (SourceJointEarAbsorption.onto R (threes R core) F core kept).comp onto
  have graphNew := SourceJointEarAbsorption.source_graph R (threes R core) F core kept
    geometry three near G q observed
  have singleNew := SourceJointEarAbsorption.source_single R (threes R core) F core kept q single
  have fibresNew := SourceJointEarAbsorption.source_fibres R (threes R core) F core kept
    near G q observed fibres
  have simpleNew := SourceJointEarAbsorption.simple R (threes R core) F simple
  have shore := NativeSourceConnectedShore.both F.map F.geometry G (P ∘ q) graphNew ontoNew
    fibresNew c
  have newCore := SourceJointEarAbsorption.core_degree R (threes R core) F core kept near
    coreDegree
  have account := SourceCollapsedRegionAccount.account rotation sphere F.map c F.geometry
    simpleNew (P ∘ q) ontoNew graphNew singleNew originalDegrees
  have rank := SourceRegionEuler.exact_rank rotation sphere side shore.1 shore.2
  have incidence := twice_regionEdges_card_eq_three_vertices_add_crossingEdges N
    (native_geometry rotation sphere).spherical.cubic faces
  have mapped := congrArg Finset.card (SourceRegionDualBoundary.cut_edges_map rotation sphere
    (NativeFiveSixDual.low originalDegrees) faces)
  rw [Finset.card_map] at mapped
  let k := Nat.card {x // (P ∘ q) x = c}
  let e := Nat.card (G.induce {x | (P ∘ q) x = c}).edgeSet
  change e + degree F.map c + _ = 3 * k + 3 at account
  change (faces).card + k = e + 1 at rank
  change (vertexSetRegionEdges N faces).card = e
  omega

include sphere originalDegrees degrees readback geometry simple onto observed single fibres
  near independent full coreDegree in
theorem covered (u v : X) (first : side u) (second : side v) (edge : G.Adj u v) :
    ∃ f ∈ faces,
      (⟨s(u,v),edge⟩ : G.edgeSet) ∈ orbitFaceBoundary rotation.toRotationSystem f := by
  let S := rotation.toRotationSystem
  have subset : ((vertexSetRegionEdges N faces).image Subtype.val) ⊆
      graphEdgesAllOnSide G side := by
    intro e member
    obtain ⟨a,incident,rfl⟩ := Finset.mem_image.mp member
    obtain ⟨face,onEdge,pure⟩ := (mem_vertexSetRegionEdges_iff N faces a).mp incident
    have boundary := (ActualDualRotation.mem_dual_endpoints S (two rotation sphere) a face).mp
      onEdge
    have ends := orbitFaceBoundary_endpoints_on_side rotation side face
      ((mem_orbitFacesAllOnSide_iff _ _ _).mp pure) a boundary
    exact (mem_graphEdgesAllOnSide_iff G side a.val).mpr ⟨a.property,ends⟩
  have counts := count rotation sphere originalDegrees R core degrees q A readback F geometry
    simple onto observed single fibres near independent full coreDegree
  have imageCard := Finset.card_image_of_injective (vertexSetRegionEdges N faces)
    (show Function.Injective (Subtype.val : G.edgeSet → Sym2 X) from Subtype.val_injective)
  have same : (vertexSetRegionEdges N faces).image Subtype.val = graphEdgesAllOnSide G side := by
    apply Finset.eq_of_subset_of_card_le subset
    rw [imageCard,card_graphEdgesAllOnSide_eq_card_inducedEdgeSet]
    simpa only [Nat.card_eq_fintype_card] using counts.ge
  have member : s(u,v) ∈ graphEdgesAllOnSide G side :=
    (mem_graphEdgesAllOnSide_iff G side _).mpr
      ⟨edge,fun w inside => by rcases Sym2.mem_iff.mp inside with rfl | rfl <;> assumption⟩
  rw [← same] at member
  obtain ⟨a,incident,raw⟩ := Finset.mem_image.mp member
  have equal : a = (⟨s(u,v),edge⟩ : G.edgeSet) := Subtype.ext raw
  obtain ⟨face,onEdge,pure⟩ := (mem_vertexSetRegionEdges_iff N faces a).mp incident
  refine ⟨face,pure,?_⟩
  rw [← equal]
  exact (ActualDualRotation.mem_dual_endpoints S (two rotation sphere) a face).mp onEdge

end
end FourColor.SourceEarRegionEdges
