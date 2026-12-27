import MettapediaFourColor.StraightDistinct
import MettapediaFourColor.LocalPortFloodDivide

/-!
# The opened disk on an arbitrary spherical cubic map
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
  (geo : WheelGeometricDomain.Data (Port.Height.Flood.turn D sph uniq))

variable (s : Strip (dual D sph) 1) (t : s.Seat)

include t in
theorem joined_centres (u v : V) (a : zone D s.Inside u) (b : zone D s.Inside v) :
    (Cap.inside G (zone D s.Inside)).Reachable u v := by
  obtain ⟨r,l,n⟩ := t.middle
  have one : s.Inside (left D r) := .inl l
  have two : s.Inside (outer D r) := .inr n
  have join (x) (h : zone D s.Inside x) :
      (Cap.inside G (zone D s.Inside)).Reachable x r.snd := by
    obtain ⟨m,rfl,hm⟩ := h
    rcases (show left D m = s.c 0 ∨ left D m = s.c 1 from hm) with i|i
    · exact zone_path hm (m := m) (n := r) rfl (l.trans i.symm)
    exact (zone_path hm (m := m) (n := r.symm) rfl (n.trans i.symm)).trans
      (cross_edge (m := r.symm) two one)
  exact (join _ a).trans (join _ b).symm

include g geo in
theorem facing_disk (f : s.Facing (Port.Height.Flood.turn D sph uniq)) : (s.window t).Disk := by
  let z := (s.window t).rim
  let I := s.Inside
  have sectors (j : Fin 7) : sector D I (z j) (z (j+1)) := by
    obtain ⟨v,hv,c⟩ := f.sector t j
    obtain ⟨m,l,r,x⟩ := corner D sph uniq c
    exact ⟨m,l.symm ▸ hv,x,r⟩
  have cover (m : G.Dart) (a : I (left D m))
      (fv : ¬I (outer D m)) (fw : ¬I (outer D (advance D m))) :
      ∃ j, outer D (advance D m) = z j ∧ outer D m = z (j+1) := by
    obtain ⟨j,l,r⟩ := f.account t a fw fv (read_corner D sph uniq m)
    exact ⟨j,l.symm,r.symm⟩
  obtain ⟨w,ring,read,exhaust⟩ := zone_ring sph g (wire_inj D sph uniq)
    (joined_centres D sph s t) (f.distinct t geo) (by decide)
    (Strip.Facing.outer t) sectors cover
  have eq : erase (dual D sph) I = Outside D (zone D I) := by
    ext v w
    constructor
    · rintro ⟨hv,hw,m,rfl,rfl⟩
      exact outside_link sph (fun a => exhaust m a.1 a.2 ⟨hv,hw⟩)
    rintro ⟨_,m,h,rfl,rfl⟩
    exact ⟨(free_of_exit h).1,(free_of_exit h).2,m,rfl,rfl⟩
  change PlanarCuts s.opened z
  rw [s.outside,eq]
  unfold z
  rw [←read]
  exact ring.planar sph g

end
end FourColor.Augment.Local.Straight
