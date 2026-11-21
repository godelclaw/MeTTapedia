import MettapediaFourColor.SourceRetainedWheelCurvature
import MettapediaFourColor.OriginalOddDefectBudget

/-!
# Closed source colouring consumers for the retained-wheel curvature bound

The original geometric wheel supplies the strict interior. Zero or one
absorbed original pentagon cannot pay the remaining five-ear boundary;
at most three cannot pay the four-ear boundary. These are complete original
source colourings, without either recursive colouring hypothesis.
-/
namespace FourColor.SourceRetainedWheelColouring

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
  (originalDegrees : ∀ x, G.degree x = 5 ∨ G.degree x = 6)
  (R : RotationSystem.{0, 0, 0} V E) (core : V) (geometry : Geometry R)
  (remaining : NativeSimpleSaturatedFrontier.Residual R core)
  (q : X → V) (A : OriginalLowOddAncestry.Data G R core)
  (readback : ∀ v, v ≠ core → q (A.vertex v) = v)
  (onto : Function.Surjective q) (observed : G.map q = rotationPrimalGraph R)
  (single : SourceConnectedFibres.SingleCore q core)
  (fibres : SourceConnectedFibres.Connected G q)
  (large : 7 ≤ Nat.card {x // q x = core})
  (remote : ∀ v, v ≠ core → ¬ (rotationPrimalGraph R).Adj core v → 5 ≤ degree R v)
  (odd : (NativeCoreParity.oddOutside R core).card ≤ 12)
  (domain : WheelGeometricDomain.Data rotation) (d : G.Dart) (six : G.degree d.fst = 6)
  (profile : ∀ i : EvenWheelBoundaryReading.Index 1,
    G.degree (EvenWheelBoundaryReading.petal rotation d i) = 6)
  (marked : ∀ x ∈ (CoreWheelEntry.occurrence rotation domain d six profile
    (by decide : Even 6)).cluster, q x = core)

include sphere originalDegrees geometry remaining readback onto observed single fibres large
  remote odd marked in
theorem colourable_of_at_most_one
    (few : (SourceCollapsedRegionAccount.pentagons (G := G) q core).card ≤ 1) :
    G.Colorable 4 := by
  rcases SourceRetainedWheelCurvature.geometric rotation sphere originalDegrees R core geometry
      remaining q A readback onto observed single fibres large remote odd domain d six profile
      marked with solved | bound
  · exact solved
  have small := (NativeSimpleSaturatedFrontier.remaining_cases R core geometry odd remaining).2.1
  omega

include sphere originalDegrees geometry remaining readback onto observed single fibres large
  remote odd marked in
theorem colourable_four_ears_of_at_most_three
    (four : (threes R core).card = 4)
    (few : (SourceCollapsedRegionAccount.pentagons (G := G) q core).card ≤ 3) :
    G.Colorable 4 := by
  rcases SourceRetainedWheelCurvature.geometric rotation sphere originalDegrees R core geometry
      remaining q A readback onto observed single fibres large remote odd domain d six profile
      marked with solved | bound
  · exact solved
  omega

include sphere originalDegrees geometry remaining readback onto observed single fibres large
  remote odd marked in
theorem remaining_cases : G.Colorable 4 ∨
    (((threes R core).card = 4 ∧
      (SourceCollapsedRegionAccount.pentagons (G := G) q core).card = 4) ∨
     ((threes R core).card = 5 ∧
      2 ≤ (SourceCollapsedRegionAccount.pentagons (G := G) q core).card)) ∧
      (SourceCollapsedRegionAccount.pentagons (G := G) q core).card ≤ 5 := by
  rcases SourceLowOddSaturatedFrontier.remaining_cases rotation sphere originalDegrees R core
      geometry remote odd remaining q A readback onto observed single fibres large with solved |
      ⟨cases,_,_⟩
  · exact Or.inl solved
  rcases SourceRetainedWheelCurvature.geometric rotation sphere originalDegrees R core geometry
      remaining q A readback onto observed single fibres large remote odd domain d six profile
      marked with solved | lower
  · exact Or.inl solved
  exact Or.inr (by omega)

include sphere originalDegrees geometry remaining readback onto observed single fibres large
  remote odd marked in
theorem colourable_of_one_odd_defect
    (few : (OriginalOddDefectBudget.exceptional G R core A).card ≤ 1) : G.Colorable 4 := by
  have count := OriginalOddDefectBudget.source_count G R core A rotation sphere originalDegrees
    q readback
  have full := (NativeSimpleSaturatedFrontier.remaining_cases R core geometry odd remaining).2.2.1
  have fewCore : (SourceCollapsedRegionAccount.pentagons (G := G) q core).card ≤ 1 := by omega
  exact colourable_of_at_most_one rotation sphere originalDegrees R core geometry remaining q A
    readback onto observed single fibres large remote odd domain d six profile marked fewCore

end
end FourColor.SourceRetainedWheelColouring
