import MettapediaFourColor.SourceEarBoundaryNormal
import MettapediaFourColor.SourcePackedFrontier

/-!
# The actual joint source-ear boundary has no branching

The supplied original ears attain the independent packing bound. Original
degrees five or six and the exact source interpretation therefore give
unique outgoing and incoming exits at every frontier vertex. The actual
boundary has exactly twice as many distinct vertices as absorbed ears.
Its global connectedness is not presumed by this statement.
-/
namespace FourColor.SourceEarBoundaryUnbranched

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
local notation "B" => SourceFaceFrontier.exits rotation faces
local notation "I" => Finset.image A.vertex (threes R core)

include sphere originalDegrees degrees readback geometry simple onto observed single fibres
  near independent full coreDegree in
theorem supplied : Set.InjOn (fun d : G.Dart => d.fst) B ∧
    Set.InjOn (fun d : G.Dart => d.snd) B ∧
    (SourceFaceFrontier.vertices rotation faces).card = 2 * (threes R core).card := by
  have selectedIndependent : ∀ u ∈ I, ∀ v ∈ I, ¬ G.Adj u v := by
    intro u first v second edge
    obtain ⟨a,atA,rfl⟩ := Finset.mem_image.mp first
    obtain ⟨b,atB,rfl⟩ := Finset.mem_image.mp second
    have awayA : a ≠ core := (Finset.mem_filter.mp atA).2.1
    have awayB : b ≠ core := (Finset.mem_filter.mp atB).2.1
    have outsideA : q (A.vertex a) ≠ core := by rw [readback a awayA]; exact awayA
    have outsideB : q (A.vertex b) ≠ core := by rw [readback b awayB]; exact awayB
    have native :=
      (SourceConnectedFibres.outside_adjacency G q core single outsideA outsideB).mpr edge
    rw [observed,readback a awayA,readback b awayB] at native
    exact independent a atA b atB native
  have sideEq : (fun x : X => q x = core ∨ q x ∈ threes R core) = side := by
    funext x
    apply propext
    exact (SourceJointEarAbsorption.core_fibre R (threes R core) F core kept (q x)).symm
  have three : ∀ v ∈ threes R core, degree R v = 3 := fun _ member =>
    (Finset.mem_filter.mp member).2.2
  have mixed (x : X) (member : x ∈ I) :
      (∃ d : G.Dart, d.fst = x ∧ dartOrbitFace rotation.toRotationSystem d ∈ faces) ∧
      (∃ d : G.Dart, d.fst = x ∧ dartOrbitFace rotation.toRotationSystem d ∉ faces) := by
    obtain ⟨v,selected,rfl⟩ := Finset.mem_image.mp member
    have result := SourceEarBoundaryPacking.mixed rotation sphere originalDegrees R core
      (threes R core) kept simple three near independent q observed single A.vertex readback
      v selected
    simpa only [sideEq] using result
  have exactCount := SourceEarBoundaryNormal.exact_boundary rotation sphere originalDegrees R core
    degrees q A readback F geometry simple onto observed single fibres near independent
    full coreDegree
  have counts := SourceFaceFrontier.exits_card rotation sphere
    (NativeFiveSixDual.low originalDegrees) faces
  have imageCard : (I).card = (threes R core).card :=
    Finset.card_image_of_injective _ A.injective
  have tight : (B).card = 2 * (I).card := by omega
  have upper (v : X) : G.degree v ≤ 6 := by rcases originalDegrees v <;> omega
  have leave := SourcePackedFrontier.source_injective rotation sphere faces I selectedIndependent
    exactCount.2.2 (NativeFiveSixDual.low originalDegrees) upper
    (fun x member => (mixed x member).1) (fun x member => (mixed x member).2) tight
  have enter := SourcePackedFrontier.target_injective rotation sphere faces I selectedIndependent
    exactCount.2.2 (NativeFiveSixDual.low originalDegrees) upper
    (fun x member => (mixed x member).1) (fun x member => (mixed x member).2) tight
  have boundary := Finset.card_image_iff.mpr leave
  refine ⟨leave,enter,?_⟩
  change (SourceFaceFrontier.vertices rotation faces).card = 2 * (threes R core).card
  change (SourceFaceFrontier.vertices rotation faces).card = (B).card at boundary
  omega

end
end FourColor.SourceEarBoundaryUnbranched
