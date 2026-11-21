import MettapediaFourColor.SourceParityLocalization

/-!
# Original colourings supplied by a deficient native odd boundary

The exact absorbed-pentagon account and remote parity localization combine:
either the original source is coloured, or the native core degree plus
its odd neighbours pays for every native odd vertex outside the core.
A deficit therefore supplies an actual complete source colouring through
the existing joint five-cut construction, rather than a reachability claim.
-/
namespace FourColor.SourceBoundaryColouring

open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open GoertzelV24FaceDualConnectedness EulerianSphere

noncomputable section
attribute [local instance] Classical.propDecidable
attribute [-instance]
  GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype
set_option backward.isDefEq.respectTransparency false

variable {X V E : Type} [Fintype X] [DecidableEq X]
  [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  {G : SimpleGraph X} [DecidableRel G.Adj] (rotation : Data G)
  (sphere : SphericalSixStarSupply.Sphere G rotation)
  (degrees : ∀ v, G.degree v = 5 ∨ G.degree v = 6)
  (R : RotationSystem.{0, 0, 0} V E) (core : V) (geometry : Geometry R)
  (simple : NativeSimpleCore.Simple R) (q : X → V)
  (onto : Function.Surjective q) (observed : G.map q = rotationPrimalGraph R)
  (single : SourceConnectedFibres.SingleCore q core)
  (fibres : SourceConnectedFibres.Connected G q)
  (large : 7 ≤ Nat.card {v // q v = core})
  (opposite : 7 ≤ Nat.card {v // q v ≠ core})

include sphere degrees geometry simple onto observed single fibres large opposite in
theorem colourable_or_bound : G.Colorable 4 ∨
    (NativeCoreParity.oddOutside R core).card ≤
      degree R core + (SourceParityLocalization.boundaryOdd R core).card := by
  rcases SourceCollapsedRegionAccount.colourable_or_resource rotation sphere R core geometry
      simple q onto observed single degrees fibres large opposite with solved | resource
  · exact Or.inl solved
  · have parity := SourceParityLocalization.bound rotation sphere degrees R core simple
      q onto observed single
    exact Or.inr (by omega)

include sphere degrees geometry simple onto observed single fibres large opposite in
theorem colourable_of_deficit
    (deficit : degree R core + (SourceParityLocalization.boundaryOdd R core).card <
      (NativeCoreParity.oddOutside R core).card) : G.Colorable 4 := by
  rcases colourable_or_bound rotation sphere degrees R core geometry simple q onto observed
      single fibres large opposite with solved | impossible
  · exact solved
  · omega

include sphere degrees geometry simple onto observed single fibres large opposite in
theorem one_ear_core_eight (coreDegree : degree R core = 8)
    (few : (SourceParityLocalization.boundaryOdd R core).card ≤ 3)
    (full : (NativeCoreParity.oddOutside R core).card = 12) : G.Colorable 4 :=
  colourable_of_deficit rotation sphere degrees R core geometry simple q onto observed single
    fibres large opposite (by omega)

end
end FourColor.SourceBoundaryColouring

#check FourColor.SourceBoundaryColouring.colourable_of_deficit
