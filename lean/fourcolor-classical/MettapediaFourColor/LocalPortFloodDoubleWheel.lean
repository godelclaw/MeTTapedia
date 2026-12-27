import MettapediaFourColor.LocalPortFloodMissingFlank

/-!
# A hexagonal centre facing a pair of adjacent pentagons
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
theorem double_wheel (d : (dual D sph).Dart) {v : Face D}
    (size : (dual D sph).degree d.fst = 6)
    (far : v ∉ Wheel.core (dual D sph) d.fst)
    (ball : ExceptBall (dual D sph) v 3 d.fst)
    (ends : ∀ i : Index 1, i = 0 ∨ i = 5 →
      let u := petal (turn D sph uniq) d (-i)
      (dual D sph).Adj u v ∧ (dual D sph).degree u = 5 ∧
        ExceptBall (dual D sph) v 4 u) : TaitColorable G := by
  let geo := geometry D sph uniq g six
  let R := turn D sph uniq
  let z (i : Index 1) := petal R d (-i)
  let a (i) := (dual D sph).degree (z i)
  have first := ends 0 (.inl rfl)
  have last := ends 5 (.inr rfl)
  have low (i) : a i = 5 ∨ a i = 6 := by
    have e : (dual D sph).Adj d.fst (z i) := petal_adjacent R d _
    have hi : a i ≤ 6 := (ball.step e).low (fun h => far (.inr (h ▸ e)))
    have lo : 5 ≤ a i := geo.minimum_degree _
    omega
  by_contra no
  have flank (i j : Index 1) (pos : i ≠ 0 ∧ i ≠ 5) (endpt : j = 0 ∨ j = 5)
      (step : -i = -j+1 ∨ -j = -i+1) : a i = 6 := by
    have off := missing_flank geo d size far first.1 last.1 pos.1 pos.2
    have e := (petal_edge_iff R d geo.cyclic (n := 1) size geo.triangular
      geo.triangle_facial (-j) (-i)).mpr step
    obtain ⟨link,pen,small⟩ := ends j endpt
    exact (low i).resolve_left fun h => no
      (pentagon_pivot D sph g six fields pen link e off (small.step e) h)
  obtain ⟨k,inst,L,ord,entry,common,s⟩ := seam_profile a first.2.1 last.2.1
    (flank 1 0 (by decide) (by decide) (by decide))
    (flank 4 5 (by decide) (by decide) (by decide)) low
  obtain ⟨A,test,pin⟩ := entry
  have hit := shared_end geo d size far first.1 last.1 ord s common
  obtain ⟨p,_⟩ := anchor_wheel geo d size s ord (actual D sph uniq g geo)
    fields ball test pin hit (disk D sph uniq g geo L d size s ord).divides
  apply no
  apply Moment.Chamber.colour (D := D) (q := fun i => PhysicalKempeBoundary.palette (p i)) sph g
  exact fun l j => p.valid (show (dual D sph).Adj (left D l) (outer D l) from
    ⟨l,rfl,rfl⟩) (PhysicalKempeBoundary.palette.injective j)

end Flood

end
end FourColor.Augment.Local.Port.Height
