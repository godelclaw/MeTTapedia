import MettapediaFourColor.SourceEarBoundaryContour
import MettapediaFourColor.SourceDegreeFibre

/-!
# The old core on the actual alternating source frontier

At saturation the enlarged source region has twice as many boundary
vertices as selected ears. Exactly half are original ear representatives;
the other half lie in the old core. Every old-core boundary point meets
two distinct original ears. Connectivity of the old core supplies a third
internal neighbour, so at most three neighbours remain outside the enlarged
region. These are geometric statements, without colouring inputs.
-/
namespace FourColor.SourceEarCoreBoundary

open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open GoertzelV24FaceOrbitIncidence GoertzelV24FaceDualConnectedness
open EulerianSphere NativeThreeFringeSupply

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

def region (x : X) : Prop := q x = core ∨ q x ∈ threes R core
def ears : Finset X := (threes R core).image A.vertex
def boundary : Finset X :=
  (SourceRegionFrontier.boundary rotation (region R core q)).filter (fun x => q x = core)

local notation "side" => region R core q
local notation "faces" => SourceRegionEuler.faces rotation side
local notation "I" => ears R core A
local notation "B" => boundary rotation R core q

omit [Fintype X] [DecidableEq X] in
theorem side_eq :
    region R core q = fun x =>
      (SourceJointEarAbsorption.project R (threes R core) F core
        (SourceJointEarColouring.core_kept R core) ∘ q) x =
      SourceJointEarAbsorption.marker R (threes R core) F core
        (SourceJointEarColouring.core_kept R core) := by
  funext x
  exact propext (SourceJointEarAbsorption.core_fibre R (threes R core) F core
    (SourceJointEarColouring.core_kept R core) (q x)).symm

include F sphere originalDegrees degrees readback geometry simple onto observed single fibres
  near independent full coreDegree in
theorem endpoints (d : G.Dart) (member : d ∈ SourceFaceFrontier.exits rotation faces) :
    (q d.fst ∈ threes R core ∧ q d.snd = core) ∨
      (q d.fst = core ∧ q d.snd ∈ threes R core) := by
  have equal := side_eq R core q F
  have result := SourceEarBoundaryNormal.cut_endpoints rotation sphere originalDegrees R core
    degrees q A readback F geometry simple onto observed single fibres near independent full
    coreDegree d
  rw [← equal] at result
  exact result member

include sphere originalDegrees readback simple observed single near independent in
theorem ear_on_boundary : I ⊆ SourceRegionFrontier.boundary rotation side := by
  intro x member
  obtain ⟨v,selected,rfl⟩ := Finset.mem_image.mp member
  have mixed := SourceEarBoundaryPacking.mixed rotation sphere originalDegrees R core
    (threes R core) (SourceJointEarColouring.core_kept R core) simple
    (fun _ h => (Finset.mem_filter.mp h).2.2) near independent q observed single A.vertex readback
    v selected
  exact SourceFaceFrontier.mixed_mem rotation sphere faces _ mixed.1 mixed.2

include F sphere originalDegrees degrees readback geometry simple onto observed single fibres
  near independent full coreDegree in
theorem count : (boundary rotation R core q).card = (threes R core).card := by
  have equal := side_eq R core q F
  obtain ⟨_,_,size⟩ := SourceEarBoundaryUnbranched.supplied rotation sphere originalDegrees R core
    degrees q A readback F geometry simple onto observed single fibres near independent full
    coreDegree
  rw [← equal] at size
  have partition := Finset.card_filter_add_card_filter_not
    (s := SourceRegionFrontier.boundary rotation side) (fun x => q x = core)
  have other : (SourceRegionFrontier.boundary rotation side).filter
      (fun x => q x ≠ core) = I := by
    ext x
    constructor
    · intro member
      obtain ⟨onBoundary,away⟩ := Finset.mem_filter.mp member
      have within := SourceRegionFrontier.boundary_inside rotation side x onBoundary
      have selected : q x ∈ threes R core := within.resolve_left away
      have off : q x ≠ core := (Finset.mem_filter.mp selected).2.1
      have same : x = A.vertex (q x) := by
        rcases single x (A.vertex (q x)) (readback (q x) off).symm with same | atCore
        · exact same
        · exact (away atCore).elim
      exact Finset.mem_image.mpr ⟨q x,selected,same.symm⟩
    · intro member
      refine Finset.mem_filter.mpr ⟨ear_on_boundary rotation sphere originalDegrees R core q A
        readback simple observed single near independent member,?_⟩
      obtain ⟨v,selected,rfl⟩ := Finset.mem_image.mp member
      rw [readback v (Finset.mem_filter.mp selected).2.1]
      exact (Finset.mem_filter.mp selected).2.1
  rw [other] at partition
  change _ + ((threes R core).image A.vertex).card = _ at partition
  rw [Finset.card_image_of_injective _ A.injective] at partition
  change (B).card + (threes R core).card = _ at partition
  change (SourceRegionFrontier.boundary rotation side).card = _ at size
  omega

include F sphere originalDegrees degrees readback geometry simple onto observed single fibres
  near independent full coreDegree in
theorem two_ears (x : X) (member : x ∈ B) :
    ∃ a ∈ I, ∃ b ∈ I, a ≠ b ∧ G.Adj x a ∧ G.Adj x b := by
  obtain ⟨onBoundary,atCore⟩ := Finset.mem_filter.mp member
  obtain ⟨d,selected,source⟩ := Finset.mem_image.mp onBoundary
  have equal := side_eq R core q F
  obtain ⟨leave,enter,_⟩ := SourceEarBoundaryUnbranched.supplied rotation sphere originalDegrees
    R core degrees q A readback F geometry simple onto observed single fibres near independent
    full coreDegree
  rw [← equal] at leave enter
  have cyclic := SourceBoundaryCycles.isCycles rotation faces leave enter
  have first : (SourceBoundaryCycles.graph rotation faces).Adj x d.snd := by
    rw [← source]
    exact (SourceBoundaryCycles.edge_mem rotation faces d).mpr (Or.inl selected)
  obtain ⟨b,different,second⟩ := cyclic.other_adj_of_adj first
  have label (y : X) (edge : (SourceBoundaryCycles.graph rotation faces).Adj x y) : y ∈ I := by
    have actual := SourceBoundaryCycles.backing rotation faces edge
    rcases (SourceBoundaryCycles.edge_mem rotation faces (⟨(x,y),actual⟩ : G.Dart)).mp edge with
        forward | reverse
    · have ends := endpoints rotation sphere originalDegrees R core degrees q A readback F
        geometry simple onto observed single fibres near independent full coreDegree _ forward
      have atEar : q y ∈ threes R core := by
        rcases ends with bad | good
        · exact ((Finset.mem_filter.mp bad.1).2.1 atCore).elim
        · exact good.2
      have away := (Finset.mem_filter.mp atEar).2.1
      have same : y = A.vertex (q y) := by
        rcases single y (A.vertex (q y)) (readback (q y) away).symm with same | bad
        · exact same
        · exact (away bad).elim
      exact Finset.mem_image.mpr ⟨q y,atEar,same.symm⟩
    · have ends := endpoints rotation sphere originalDegrees R core degrees q A readback F
        geometry simple onto observed single fibres near independent full coreDegree _ reverse
      have atEar : q y ∈ threes R core := by
        rcases ends with good | bad
        · exact good.1
        · exact ((Finset.mem_filter.mp bad.2).2.1 atCore).elim
      have away := (Finset.mem_filter.mp atEar).2.1
      have same : y = A.vertex (q y) := by
        rcases single y (A.vertex (q y)) (readback (q y) away).symm with same | bad
        · exact same
        · exact (away bad).elim
      exact Finset.mem_image.mpr ⟨q y,atEar,same.symm⟩
  exact ⟨d.snd,label _ first,b,label _ second,different,
    SourceBoundaryCycles.backing rotation faces first,
    SourceBoundaryCycles.backing rotation faces second⟩

end
end FourColor.SourceEarCoreBoundary
