import MettapediaFourColor.SourceTripleEarColouring

/-!
# Only four and five ears remain under the actual source invariant

The closed one-, two- and three-ear source colourings consume the matching
geometric cases of the simple saturated frontier. The required original
labels and quotient are explicit inputs, not consequences asserted for
every older native history. No recursive colouring is used by this consumer.
-/
namespace FourColor.SourceLowOddSaturatedFrontier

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
  (geometry : Geometry R)
  (remote : ∀ v, v ≠ core → ¬ (rotationPrimalGraph R).Adj core v → 5 ≤ degree R v)
  (odd : (NativeCoreParity.oddOutside R core).card ≤ 12)
  (remaining : NativeSimpleSaturatedFrontier.Residual R core)
  (q : X → V) (A : OriginalLowOddAncestry.Data G R core)
  (readback : ∀ v, v ≠ core → q (A.vertex v) = v)
  (onto : Function.Surjective q) (observed : G.map q = rotationPrimalGraph R)
  (single : SourceConnectedFibres.SingleCore q core)
  (fibres : SourceConnectedFibres.Connected G q)
  (large : 7 ≤ Nat.card {v // q v = core})

include sphere originalDegrees geometry remote odd remaining readback onto observed single fibres
  large in
theorem remaining_cases : G.Colorable 4 ∨
    ((threes R core).card = 4 ∨ (threes R core).card = 5) ∧
      (NativeCoreParity.oddOutside R core).card = 12 ∧
      degree R core = 2 * (threes R core).card + 6 := by
  obtain ⟨positive,few,full,balance⟩ :=
    NativeSimpleSaturatedFrontier.remaining_cases R core geometry odd remaining
  by_cases one : (threes R core).card = 1
  · exact Or.inl (SourceLowOddColouring.supplied_single_ear rotation sphere originalDegrees
      R core q A readback geometry remaining.simple onto observed single fibres large
      remaining.degrees full one (by omega))
  by_cases two : (threes R core).card = 2
  · exact Or.inl (SourceJointEarColouring.supplied_two_ear rotation sphere originalDegrees
      R core remaining.degrees q A readback geometry remaining.simple onto observed single
      fibres large remote remaining.isolated full two (by omega))
  by_cases three : (threes R core).card = 3
  · exact Or.inl (SourceTripleEarColouring.supplied_three_ear rotation sphere originalDegrees
      R core remaining.degrees q A readback geometry remaining.simple onto observed single
      fibres large remote remaining.isolated full three (by omega))
  exact Or.inr ⟨by omega,full,balance⟩

end
end FourColor.SourceLowOddSaturatedFrontier
