import MettapediaFourColor.SourceSmallCurvatureRegion
import MettapediaFourColor.SourceJointEarColouring
import MettapediaFourColor.SourceJointEarCount

/-!
# The three-ear original-source branch is closed

After joint absorption, the actual core has degree nine and absorbs at
most three original pentagons. Unless the original source is already
coloured, the source region account forces tight density. Its old core
and three distinct original ears give at least ten region vertices,
contrary to the geometric nine-vertex bound. No recursive colouring
hypothesis or post-deletion parity assumption is used.
-/
namespace FourColor.SourceTripleEarColouring

open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open GoertzelV24FaceDualConnectedness EulerianSphere NativeThreeFringeSupply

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
  (large : 7 ≤ Nat.card {v // q v = core})

include F sphere originalDegrees degrees readback geometry simple onto observed single fibres
  large in
theorem colourable
    (near : ∀ v ∈ threes R core, (rotationPrimalGraph R).Adj core v)
    (full : (NativeCoreParity.oddOutside R core).card = 12)
    (threeEars : (threes R core).card = 3) (twelve : degree R core = 12) : G.Colorable 4 := by
  have kept := SourceJointEarColouring.core_kept R core
  let P : V → F.Vertex := SourceJointEarAbsorption.project R (threes R core) F core kept
  let c : F.Vertex := SourceJointEarAbsorption.marker R (threes R core) F core kept
  let next := P ∘ q
  have three : ∀ v ∈ threes R core, degree R v = 3 := fun _ member =>
    (Finset.mem_filter.mp member).2.2
  have readbackEars : ∀ v ∈ threes R core, q (A.vertex v) = v := fun v member =>
    readback v (Finset.mem_filter.mp member).2.1
  have simpleNew := SourceJointEarAbsorption.simple R (threes R core) F simple
  have ontoNew : Function.Surjective next :=
    (SourceJointEarAbsorption.onto R (threes R core) F core kept).comp onto
  have graphNew : G.map next = rotationPrimalGraph F.map :=
    SourceJointEarAbsorption.source_graph R (threes R core) F core kept geometry three near G q
      observed
  have singleNew : SourceConnectedFibres.SingleCore next c :=
    SourceJointEarAbsorption.source_single R (threes R core) F core kept q single
  have fibresNew : SourceConnectedFibres.Connected G next :=
    SourceJointEarAbsorption.source_fibres R (threes R core) F core kept near G q observed fibres
  have newCore := SourceJointEarAbsorption.core_degree R (threes R core) F core kept near
    (by omega)
  change degree F.map c = (threes R core).card + 6 at newCore
  have coreNine : degree F.map c = 9 := by omega
  have grow := SourceJointEarCount.lower R (threes R core) F core kept q A.vertex A.injective
    readbackEars
  change Nat.card {v // q v = core} + (threes R core).card ≤ Nat.card {v // next v = c} at grow
  have largeNew : 10 ≤ Nat.card {v // next v = c} := by omega
  have enough := SourceLowOddColouring.outside_card F.map c next simpleNew ontoNew singleNew
  have oppositeNew : 7 ≤ Nat.card {v // next v ≠ c} := by omega
  have budget := SourceJointEarColouring.ear_budget rotation sphere originalDegrees R core
    degrees q A readback F
  change (SourceCollapsedRegionAccount.pentagons (G := G) next c).card +
    (NativeCoreParity.oddOutside R core).card ≤ 12 + (threes R core).card at budget
  have few : (SourceCollapsedRegionAccount.pentagons (G := G) next c).card ≤ 3 := by omega
  rcases SourceCollapsedRegionAccount.colourable_or_resource rotation sphere F.map c
      F.geometry simpleNew next ontoNew graphNew singleNew originalDegrees fibresNew
      (by omega) oppositeNew with solved | resource
  · exact solved
  · have exactCount := SourceCollapsedRegionAccount.account rotation sphere F.map c F.geometry
      simpleNew next ontoNew graphNew singleNew originalDegrees
    have tight : Nat.card (G.induce {v | next v = c}).edgeSet + 9 =
        3 * Nat.card {v // next v = c} := by omega
    have shores := NativeSourceConnectedShore.both F.map F.geometry G next graphNew ontoNew
      fibresNew c
    have small := SourceSmallCurvatureRegion.bound rotation sphere originalDegrees
      (fun v => next v = c) shores.1 shores.2 oppositeNew tight
      (by simpa only [SourceCollapsedRegionAccount.pentagons] using few)
    omega

omit F in
include sphere originalDegrees degrees readback geometry simple onto observed single fibres
  large in
theorem supplied_three_ear
    (remote : ∀ v, v ≠ core → ¬ (rotationPrimalGraph R).Adj core v → 5 ≤ degree R v)
    (isolated : ∀ v, v ≠ core → degree R v = 3 → ∀ w, w ≠ core →
      (rotationPrimalGraph R).Adj v w → degree R w = 6)
    (full : (NativeCoreParity.oddOutside R core).card = 12)
    (threeEars : (threes R core).card = 3) (twelve : degree R core = 12) : G.Colorable 4 := by
  have three : ∀ v ∈ threes R core, degree R v = 3 := fun _ member =>
    (Finset.mem_filter.mp member).2.2
  have near : ∀ v ∈ threes R core, (rotationPrimalGraph R).Adj core v := by
    intro v member
    obtain ⟨away,atThree⟩ := (Finset.mem_filter.mp member).2
    by_contra absent
    have lower := remote v away absent
    omega
  have independent : ∀ u ∈ threes R core, ∀ v ∈ threes R core,
      ¬ (rotationPrimalGraph R).Adj u v := by
    intro u first v second edge
    obtain ⟨away,atThree⟩ := (Finset.mem_filter.mp first).2
    obtain ⟨otherAway,otherThree⟩ := (Finset.mem_filter.mp second).2
    have six := isolated u away atThree v otherAway edge
    omega
  obtain ⟨F⟩ := NativeEarBatch.supplied R (threes R core) geometry three independent
  exact colourable rotation sphere originalDegrees R core degrees q A readback F geometry simple
    onto observed single fibres large near full threeEars twelve

end
end FourColor.SourceTripleEarColouring
