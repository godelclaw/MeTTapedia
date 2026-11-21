import MettapediaFourColor.SourceRetainedWheelInteriorFrame
import MettapediaFourColor.SourceThreePentagonFlatStar

/-!
# Three absorbed pentagons close the retained-wheel five-ear branch

The actual source supplies the all-six hub star, the seven-vertex
component and the ten-vertex interior bound. Its edge deficit is nine
or ten unless the source is already coloured. The independent tight
region laws then reconstruct a complete colouring of the source.
-/
namespace FourColor.SourceRetainedWheelThreePentagons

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

local notation "m" => Finset.card (threes R core)
local notation "p" => Finset.card (SourceCollapsedRegionAccount.pentagons (G := G) q core)
local notation "side" => SourceEarCoreBoundary.region R core q
local notation "I" => SourceRegionFrontier.interior rotation side
local notation "P" => CoreWheelEntry.occurrence rotation domain d six profile (by decide : Even 6)

include sphere originalDegrees geometry remaining readback onto observed single fibres large
  remote odd marked in
theorem five_ears (five : m = 5) (few : p ≤ 3) : G.Colorable 4 := by
  have frame := SourceRetainedWheelInteriorFrame.supplied rotation R core q sphere originalDegrees
    geometry remaining A readback onto observed single fibres large remote odd domain d six
    profile marked
  have many : 10 ≤ Nat.card {x // I x} := by have bound := frame.lower; omega
  have pentagons : (Finset.univ.filter (fun x => I x ∧ G.degree x = 5)).card ≤ 3 :=
    frame.pentagons.trans few
  have budget : 3 * Nat.card {x // I x} ≤ Nat.card (G.induce {x | I x}).edgeSet + 10 := by
    have bound := frame.budget
    omega
  rcases SourceRegionComponentSlack.colourable_or_connected G I (P).hub frame.hub rotation sphere
      originalDegrees frame.outside frame.opposite (by omega) frame.component with
      solved | connected
  · exact solved
  rcases SourceConnectedExteriorDensity.colourable_or_bound rotation sphere originalDegrees I
      frame.outside (by omega) frame.opposite with solved | sparse
  · exact solved
  by_cases tight : Nat.card (G.induce {x | I x}).edgeSet + 9 = 3 * Nat.card {x // I x}
  · have bound := SourceSmallCurvatureRegion.bound rotation sphere originalDegrees I connected
      frame.outside frame.opposite tight pentagons
    exact False.elim (by omega)
  · exact SourceThreePentagonFlatStar.colourable rotation sphere originalDegrees I connected
      frame.outside many frame.opposite (by omega) pentagons (P).hub frame.hub frame.six
      frame.star_inside frame.star_six

include sphere originalDegrees geometry remaining readback onto observed single fibres large
  remote odd marked in
theorem remaining_cases : G.Colorable 4 ∨ m = 5 ∧ 4 ≤ p ∧ p ≤ 5 := by
  rcases SourceRetainedWheelBalanced.remaining_cases rotation sphere originalDegrees R core
      geometry remaining q A readback onto observed single fibres large remote odd domain d six
      profile marked with solved | cases
  · exact Or.inl solved
  by_cases few : p ≤ 3
  · exact Or.inl (five_ears rotation sphere originalDegrees R core geometry remaining q A readback
      onto observed single fibres large remote odd domain d six profile marked cases.1 few)
  · exact Or.inr (by omega)

end
end FourColor.SourceRetainedWheelThreePentagons
