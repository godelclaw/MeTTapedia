import MettapediaFourColor.StraightPoleLowPetal
import MettapediaFourColor.LocalPortFloodDivide

/-!
# Exterior supply at any number of large vertices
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
variable (six : CubicDualInternallySixConnected G)
include g six

theorem covered_by_fives
    (fields : ∀ ⦃x z⦄, (H).Adj x z → (H).degree z = 5 →
      ∃ p, Vertex.Proper (Wheel.puncture H x) p)
    (no : ¬TaitColorable G) : Covered H := by
  intro x y five e dy
  by_contra! h
  let shared := unique_edges D sph g six.1
  let ok := geometry D sph shared g six
  obtain ⟨p,hp⟩ := fields e.symm five
  obtain ⟨q,_,proper⟩ := near_route D sph shared g ok e.symm dy five
    (fun z hz => Nat.le_of_lt_succ (h z hz)) hp
  exact no (Chamber.colour (D := D) (q := q) sph g
    (fun l => proper (show (H).Adj (left D l) (outer D l) from ⟨l,rfl,rfl⟩)))

theorem low_covered (fields : LowWheels H) (no : ¬TaitColorable G) : Covered H :=
  covered_by_fives D sph g six (fun _ _ e eq => fields e (by omega)) no

theorem protected_by_fives
    (arcs : ∀ ⦃x y z⦄, (H).Adj x y → (H).Adj x z → z ≠ y → (H).degree z = 5 →
      ∃ p, Vertex.Proper (Arc.graph H x y) p)
    (fail : ¬TaitColorable G) : Protected H := by
  intro v p y q high vp vy vq yp yq ne dp dy dq
  let shared := unique_edges D sph g six.1
  let ok := geometry D sph shared g six
  by_contra no
  have low (r) (e : (H).Adj y r) (vr : v ≠ r) : (H).degree r ≤ 6 :=
    le_of_not_gt fun h => no ⟨v,r,vr,vy.symm,high,e,h⟩
  obtain ⟨field,start⟩ := arcs vy.symm yp vp.ne.symm dp
  have bound : 5 ≤ (H).degree y := ok.minimum_degree y
  have solved : ∃ z, Vertex.Route (Arc.graph H y v) field z ∧ Vertex.Proper H z := by
    rcases dy.eq_or_lt with h|h
    · exact flanked_route ok (arc_disks D sph shared g ok)
        vp vy vq yp yq ne dp h dq low start
    exact short_arc_route ok (arc_disks D sph shared g ok)
      vp vy vq yp yq ne dp (le_antisymm (Nat.le_of_lt_succ h) bound) dq low start
  obtain ⟨z,_,proper⟩ := solved
  exact fail (Chamber.colour (D := D) (q := z) sph g
    (fun l => proper (show (H).Adj (left D l) (outer D l) from ⟨l,rfl,rfl⟩)))

theorem low_protected (arcs : LowArcs H) (fail : ¬TaitColorable G) : Protected H :=
  protected_by_fives D sph g six (fun _ _ _ a b n eq => arcs a b n (by omega)) fail

omit six in
include geo in
theorem lone_fits (fields : LowWheels H) {v} (lone : ¬Touch H v) (fit : FitsRim R v) :
    TaitColorable G := by
  obtain ⟨d,n,k,inst,L,rfl,hub,order,win,low⟩ := fit
  have small : (H).degree d.snd ≤ 6 := le_of_not_gt (fun b => lone ⟨_,d.adj,b⟩)
  obtain ⟨p,hp⟩ := fields d.adj small
  obtain ⟨q,_,proper⟩ := wheel_route D sph uniq g geo order win d hub low hp
  exact Chamber.colour (D := D) (q := q) sph g
    (fun l => proper (show (H).Adj (left D l) (outer D l) from ⟨l,rfl,rfl⟩))

end
end Sphere
end FourColor.Augment.Local.Straight
