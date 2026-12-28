import MettapediaFourColor.StraightPoleFlanked
import MettapediaFourColor.StraightAxisGain
import MettapediaFourColor.StraightPoleLoopColour
import MettapediaFourColor.LocalPortFloodDivide

/-!
# An exposed patch in the spherical dual
-/
namespace FourColor.Augment.Local.Straight
namespace Sphere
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
  (geo : WheelGeometricDomain.Data (Port.Height.Flood.turn D sph uniq))

local notation "H" => (dual D sph)
local notation "R" => (Port.Height.Flood.turn D sph uniq)

open Port.Wheel Surround Port.Dual.Moment.Chamber
include g geo in
theorem arc_disks : ArcDisks geo := by
  intro n e deg s O pos k nz L a prof
  refine arc_divides D sph uniq g geo a e deg prof ?_
  intro i t
  have two : (1 : Fin (s+2)) + 1 = 0 := by
    rw [add_assoc] at t
    exact add_left_cancel (t.trans (add_zero _).symm)
  have := congrArg Fin.val two
  change 2 % (s+2) = 0 at this
  rw [Nat.mod_eq_of_lt (by omega)] at this
  contradiction

def ArcFields {W : Type} (K : SimpleGraph W) :=
  ∀ ⦃y v⦄, K.Adj y v → ∃ p, Vertex.Proper (Arc.graph K y v) p

include g in
theorem arc_fields (all : ∀ i j, G.Adj i j → ∃ f, Single G i j f) : ArcFields H := by
  intro y v yv
  obtain ⟨p,_,good⟩ := open_edge D sph g yv all
  refine ⟨p,?_⟩
  intro i j e eq
  rcases good e.2.2 eq with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact e.1 ⟨.inl rfl,yv.ne⟩
  exact e.2.1 ⟨.inl rfl,yv.ne⟩

variable (six : CubicDualInternallySixConnected G)
include g six in
theorem flanked_tait (fields : ArcFields H)
    {v p y q : Face D} (vp : (H).Adj v p) (vy : (H).Adj v y) (vq : (H).Adj v q)
    (yp : (H).Adj y p) (yq : (H).Adj y q) (ne : p ≠ q)
    (dp : (H).degree p = 5) (dy : (H).degree y = 6) (dq : (H).degree q = 5)
    (low : ∀ r, (H).Adj y r → v ≠ r → (H).degree r ≤ 6) :
    TaitColorable G := by
  let shared := unique_edges D sph g six.1
  let ok := geometry D sph shared g six
  obtain ⟨field,start⟩ := fields vy.symm
  obtain ⟨z,_,proper⟩ := flanked_route ok (arc_disks D sph shared g ok)
    vp vy vq yp yq ne dp dy dq low start
  exact Chamber.colour (D := D) (q := z) sph g
    (fun l => proper (show (H).Adj (left D l) (outer D l) from ⟨l,rfl,rfl⟩))

end
end Sphere
end FourColor.Augment.Local.Straight
