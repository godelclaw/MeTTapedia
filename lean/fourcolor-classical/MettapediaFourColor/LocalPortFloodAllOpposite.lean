import MettapediaFourColor.LocalPortFloodOpposed

/-!
# An opposite pair at every contact of an isolated pentagon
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


/-- No condition about an existing colouring enters the profile. -/
def AllOpposite :=
  ∀ d : (dual D sph).Dart, Isolated (dual D sph) d.snd →
    ∀ i : Index 1, (dual D sph).degree (petal (turn D sph uniq) d (-i)) =
      Partition.Rim566566.shell.width i + 4

include g six in
theorem force_opposite {r : V → F2} {U : Finset V} (state : Narrow G r U)
    (low : ∀ i, ShortFaces.size D.toRotationSystem i ≤ 6)
    (no : ¬∃ q, Better G r q) : AllOpposite D sph uniq := by
  intro d iso
  have hi (i) : (dual D sph).degree i ≤ 6 := by
    rw [dual_degree D sph uniq]
    exact low i
  have wide := iso.2 _ d.adj.symm
  have off : ¬Paired (dual D sph) d.snd :=
    fun e => no (paired_gain D sph g six low iso e state)
  exact opposed_profile (geometry D sph uniq g six) d wide iso off hi
    (fun clean => no (plain_gain D sph g six low iso.1 d.adj.symm wide clean state))

end Flood

end
end FourColor.Augment.Local.Port.Height
