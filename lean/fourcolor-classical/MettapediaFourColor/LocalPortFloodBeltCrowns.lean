import MettapediaFourColor.LocalPortFloodBelt

/-!
# The two ways a pentagon can obstruct the hexagonal belt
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


variable (fields : WheelFields (dual D sph))


include g six fields in
theorem private_pentagon {p s v : Face D}
    (five : (dual D sph).degree p = 5) (pet : (dual D sph).Adj p s)
    (link : (dual D sph).Adj s v) (far : v ∉ Wheel.core (dual D sph) p)
    (only : ∀ t, (dual D sph).Adj p t → (dual D sph).Adj v t → t = s)
    (ball : ExceptBall (dual D sph) v 5 v) : TaitColorable G := by
  by_contra no
  have h := (belt D sph g six fields ball no).single p s pet link far only
  exact (by decide : (5 : ℕ) ≠ 6) (five.symm.trans h)

include g six in
theorem unique_large_belt {v : Face D}
    (major : ∀ a, 7 ≤ (dual D sph).degree a → a = v)
    (bad : ¬Belt (dual D sph) v) : TaitColorable G := by
  by_contra no
  exact bad (belt D sph g six (fields_from_geometry D sph g six (.inl (one_large major)))
    (ExceptBall.of_global major) no)

def CrownsBelt : Prop :=
  ∀ v, 7 ≤ ShortFaces.size D.toRotationSystem v →
    SecondLarge D sph v v 5 ∨ Belt (dual D sph) v

include g six fields in
theorem belt_crowns (no : ¬TaitColorable G) : CrownsBelt D sph := by
  intro v _
  apply or_iff_not_imp_left.mpr
  intro h
  apply belt D sph g six fields _ no
  by_contra fail
  obtain ⟨i,d,m,w⟩ := not_except_iff.mp fail
  exact h ⟨i,d,m.trans (dual_degree D sph (unique_edges D sph g six.1) i).le,w⟩

end Flood

end
end FourColor.Augment.Local.Port.Height
