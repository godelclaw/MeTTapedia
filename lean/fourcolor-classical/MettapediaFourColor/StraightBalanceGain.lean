import MettapediaFourColor.StraightAlternativeReading
import MettapediaFourColor.LocalPortFloodGeometry
import MettapediaFourColor.LocalGeometric

/-!
# Geometric supply and strict gain from unbalanced class counts
-/
namespace FourColor.Augment.Local.Straight
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false

open SimpleGraphDartRotation ExceptionalCoreOrientation
open GoertzelV24FaceOrbitIncidence GoertzelV24TwoEdgeCutMinimality
open GoertzelV24FaceDualConnectedness GoertzelV24BridgelessFaceTwoSided
open Port Port.Dual Port.Dual.Moment Port.Height.Flood

attribute [local instance] Classical.propDecidable perimeterNeighbours
attribute [-instance]
  GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  (D : Data G) (sph : BridgelessSphericalCubicMapData D.toRotationSystem)
  (uniq : PairwiseUniqueSharedInteriorEdges (orbitFaceBoundary D.toRotationSystem) Finset.univ)
  (g : Geometry G)
  (six : CubicDualInternallySixConnected G)
  {r : V → F2} {U : Finset V}

open Window

/-- All predicates closed under component exchanges, including the
orbit of any one proper exterior field. -/
def Balanced {W : Type} {H : SimpleGraph W} (s : Window H) :=
  ∀ (P : (W → Ink) → Prop), Stable H P → ∀ c : Names,
    Nat.card (s.Starts c P) = Nat.card (s.mirror.Starts c.other P)

include g in
theorem of_finish {s : Strip (dual D sph) 1} {p : Face D → Ink}
    (h : s.Finish p) : TaitColorable G := by
  obtain ⟨_,_,f,_⟩ := h
  apply Moment.Chamber.colour (D := D) (q := fun i => f i) sph g
  exact fun l u => f.valid (show (dual D sph).Adj (left D l) (outer D l) from
    ⟨l,rfl,rfl⟩) u

include g in
theorem balance_of_failure {s : Strip (dual D sph) 1} {t : s.Seat}
    (disk : (s.window t).Disk) (no : ¬TaitColorable G) : Balanced (s.window t) := by
  intro P stable c
  apply Window.balance disk stable c
  exact fun _ ok _ h => no (of_finish D sph g (Strip.finish t ok h))

include g six in
theorem window_supply {x y : Face D} (five : (dual D sph).degree x = 5)
    (hex : (dual D sph).degree y = 6) (edge : (dual D sph).Adj x y) :
    ∃ (s : Strip (dual D sph) 1) (t : s.Seat),
      s.c 0 = x ∧ s.c 1 = y ∧ (s.window t).Disk := by
  let u := unique_edges D sph g six.1
  exact window_disk D sph u g (Port.Height.Flood.geometry D sph u g six) five hex edge

include g in
theorem imbalance_gain (state : Narrow G r U) {s : Strip (dual D sph) 1} {t : s.Seat}
    (disk : (s.window t).Disk) (fails : ¬Balanced (s.window t)) : ∃ q, Better G r q :=
  gain_of_tait g state (Classical.byContradiction fun no =>
    fails (balance_of_failure D sph g disk no))

end
end FourColor.Augment.Local.Straight
