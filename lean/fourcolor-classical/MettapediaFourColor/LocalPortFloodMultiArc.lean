import MettapediaFourColor.LocalPortMultiArcRestore
import MettapediaFourColor.LocalPortFloodDivide

/-!
# The boundary left by retaining any collection of petals

The deleted zone is connected through the hub. Its dual cut
is read in both directions, including at a run of retained petals.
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
  (geo : WheelGeometricDomain.Data (turn D sph uniq))
  {n k s : ℕ} [NeZero k] [NeZero s] {keep : Index n → Bool} {O : Layout n s} {L : Layout n k} (a : MultiArc.Align keep O L)
  (d : (dual D sph).Dart) (degree : (dual D sph).degree d.fst = n + 5)
  (profile : ∀ i : Index n, (dual D sph).degree (petal (turn D sph uniq) d (-i)) = L.width i + 4)

local notation "I" => MultiArc.hidden keep (turn D sph uniq) d

theorem multi_inside (x y : V) (s : zone D I x) (t : zone D I y) :
    (Cap.inside G (zone D I)).Reachable x y := by
  obtain ⟨r,h⟩ := (wire D sph uniq).surjective d
  have l : left D r = d.fst := congrArg (fun e : (dual D sph).Dart => e.fst) h
  have hub : I d.fst := .inl rfl
  suffices ∀ z, zone D I z → (Cap.inside G (zone D I)).Reachable z r.snd from
    (this x s).trans (this y t).symm
  rintro z ⟨e,rfl,m⟩
  rcases m with h|⟨i,hi,h⟩
  · exact zone_path hub h l
  obtain ⟨b,u,v⟩ : (dual D sph).Adj d.fst (left D e) := by
    rw [h]; exact petal_adjacent _ _ _
  have m : I (left D e) := .inr ⟨i,hi,h⟩
  have hub' : I (left D b) := .inl u
  exact (zone_path m (m := e) (n := b.symm) rfl v).trans
    ((cross_edge (m := b.symm) (show I (outer D b) from
        (show outer D b = left D e from v).symm ▸ m) hub').trans
      (zone_path hub u l))

local notation "b" => MultiArc.boundary a geo d degree profile

include g in
theorem multi_divides :
    Divides (MultiArc.graph keep (turn D sph uniq) d) b := by
  have sectors (j : Fin s) : sector D I (b j) (b (j+1)) := by
    obtain ⟨i,ne,c⟩ := MultiArc.forward a (geo) d degree profile j
    obtain ⟨e,h,v,w⟩ := corner D sph uniq c
    refine ⟨e,?_,w,v⟩
    rw [h]
    exact ne
  have account (e : G.Dart) (h : I (left D e))
      (fv : ¬I (outer D e)) (fw : ¬I (outer D (advance D e))) :
      ∃ j, outer D (advance D e) = b j ∧ outer D e = b (j+1) := by
    exact MultiArc.backward a geo d degree profile h (read_corner D sph uniq e) fv fw
  obtain ⟨f,ring,read,exhaust⟩ := zone_ring sph
    g (wire_inj D sph uniq) (multi_inside D sph uniq (keep := keep) d)
    (MultiArc.distinct a geo d degree profile) a.order.long
    (MultiArc.off a (geo) d degree profile) sectors account
  have eq : MultiArc.graph keep (turn D sph uniq) d = Outside D (zone D I) := by
    ext v w
    constructor
    · rintro ⟨hv,hw,e,rfl,rfl⟩
      exact outside_link sph
        (fun h => exhaust e h.1 h.2 ⟨hv,hw⟩)
    rintro ⟨_,e,t,rfl,rfl⟩
    exact ⟨(free_of_exit t).1,(free_of_exit t).2,e,rfl,rfl⟩
  rw [eq,← read]
  exact (ring.planar sph g).divides

end Flood

end
end FourColor.Augment.Local.Port.Height
