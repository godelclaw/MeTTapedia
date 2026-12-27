import MettapediaFourColor.LocalPortFloodFlags

/-!
# Colouring a five-six sphere without a smaller-map hypothesis
-/
namespace FourColor.Augment.Local.Port.Height
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace Flood
open FourColor.Augment.Local.Port.Dual RimWord FourColor.Augment.Local.Port.Dual.PlanarCuts
attribute [local instance] Classical.propDecidable
variable {W : Type} {H J : SimpleGraph W} {p q : W → Ink}

open SimpleGraphDartRotation ExceptionalCoreOrientation ExceptionalCoreCollision ExceptionalOverlap
open GoertzelV24FaceOrbitIncidence GoertzelV24TwoEdgeCutMinimality
open GoertzelV24FaceDualConnectedness GoertzelV24BridgelessFaceTwoSided
open EvenWheelBoundaryReading
open Fin.NatCast
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
attribute [-instance]
  GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype

attribute [local instance] perimeterNeighbours
open FourColor.Augment.Local.Port.Wheel

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  (D : Data G) (sph : BridgelessSphericalCubicMapData D.toRotationSystem)
  (uniq : PairwiseUniqueSharedInteriorEdges (orbitFaceBoundary D.toRotationSystem) Finset.univ)
  (g : Geometry G)
  (six : CubicDualInternallySixConnected G)

variable (low : ∀ i, ShortFaces.size D.toRotationSystem i ≤ 6)


include sph g six low in
theorem five_six_colour : TaitColorable G := by
  have many := ShortFaces.twelve D.toRotationSystem sph (Contact.girth D sph g)
  obtain ⟨p,h⟩ := Finset.card_pos.mp (lt_of_lt_of_le (by decide : 0 < 12) many)
  have five : ShortFaces.size D.toRotationSystem p = 5 := (Finset.mem_filter.mp h).2.1
  by_cases t : AtTriple D p
  · exact at_cluster D sph g six low five t
  exact away_colour D sph g six low five t

include sph g six low in
theorem five_six_gain {r : V → F2} {U : Finset V} (state : Narrow G r U) : ∃ q, Better G r q :=
  gain_of_tait g state (five_six_colour D sph g six low)

end Flood

end
end FourColor.Augment.Local.Port.Height
