import MettapediaFourColor.LocalPortFloodSphere

/-!
# The wheel perimeter on the original spherical rotation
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
  {n k : ℕ} [NeZero k] (L : Layout n k) (d : (dual D sph).Dart)
  (degree : (dual D sph).degree d.fst = n + 5)
  (profile : ∀ i : Index n, (dual D sph).degree (petal (turn D sph uniq) d (-i)) = L.width i + 4)
  (ord : L.Ordered)


include sph uniq in
theorem wire_inj (e f : G.Dart) (l : left D e = left D f) (r : outer D e = outer D f) :
    e = f :=
  (wire D sph uniq).injective (SimpleGraph.Dart.ext _ _ (Prod.ext l r))

theorem corner {u v w : Face D} (h : Corner (turn D sph uniq) u v w) : cornerAt D u v w := by
  obtain ⟨e,_,step⟩ := h
  obtain ⟨z,hz⟩ := (wire D sph uniq).surjective ⟨(u,v),e⟩
  have turn : wire D sph uniq (advance D z) =
      (turn D sph uniq).vertexRotation (wire D sph uniq z) :=
    (ActualDualRotation.data_step D.toRotationSystem
      (BridgelessSphericalCubicMapData.orbitFacesTwoSided _ sph)
      uniq z).symm
  rw [hz,step] at turn
  exact ⟨z,congrArg (fun r : (dual D sph).Dart => r.fst) hz,
    congrArg (fun r : (dual D sph).Dart => r.snd) hz,
    congrArg (fun r : (dual D sph).Dart => r.snd) turn⟩

theorem read_corner (e : G.Dart) :
    Corner (turn D sph uniq) (left D e) (outer D e) (outer D (advance D e)) := by
  let δ := wire D sph uniq
  have t : (turn D sph uniq).vertexRotation (δ e) = δ (advance D e) :=
    ActualDualRotation.data_step D.toRotationSystem
      (BridgelessSphericalCubicMapData.orbitFacesTwoSided _ sph)
      uniq e
  have a : (dual D sph).Adj (left D e) (outer D (advance D e)) := by
    exact ⟨advance D e,advance_left e,rfl⟩
  refine ⟨(δ e).adj,a,t.trans ?_⟩
  exact SimpleGraph.Dart.ext _ _ (Prod.ext (advance_left e) rfl)

abbrev region (v : Face D) := v ∈ Wheel.core (dual D sph) d.fst

include uniq in
theorem inside (x y : V) (s : zone D (region D sph d) x)
    (t : zone D (region D sph d) y) :
    (Cap.inside G (zone D (region D sph d))).Reachable x y := by
  obtain ⟨r,h⟩ := (wire D sph uniq).surjective d
  have l : left D r = d.fst := congrArg (fun e : (dual D sph).Dart => e.fst) h
  have hub : d.fst ∈ Wheel.core (dual D sph) d.fst := .inl rfl
  suffices ∀ z, zone D (region D sph d) z →
      (Cap.inside G (zone D (region D sph d))).Reachable z r.snd from
    (this x s).trans (this y t).symm
  rintro z ⟨e,rfl,a|⟨b,u,v⟩⟩
  · exact zone_path hub a l
  have m : left D e ∈ Wheel.core (dual D sph) d.fst := .inr ⟨b,u,v⟩
  have hub' : left D b ∈ Wheel.core (dual D sph) d.fst := .inl u
  exact (zone_path m (m := e) (n := b.symm) rfl v).trans
    ((cross_edge (m := b.symm) (show outer D b ∈ Wheel.core (dual D sph) d.fst from
      .inr ⟨b,u,rfl⟩) hub').trans (zone_path hub u l))

include g in
theorem disk :
    PlanarCuts (Wheel.puncture (dual D sph) d.fst) (L.z geo d degree profile ord) := by
  let I := region D sph d
  let z := L.z geo d degree profile ord
  have sectors (j : Fin k) : sector D I (z j) (z (j+1)) := by
    obtain ⟨i,c⟩ := L.forward geo d degree profile ord j
    obtain ⟨e,h,v,w⟩ := corner D sph uniq c
    refine ⟨e,?_,w,v⟩
    rw [h]
    exact .inr (EvenWheelBoundaryReading.petal_adjacent (turn D sph uniq) d (-i))
  have account (e : G.Dart) (s : I (left D e))
      (fv : ¬I (outer D e)) (fw : ¬I (outer D (advance D e))) :
      ∃ j, outer D (advance D e) = z j ∧ outer D e = z (j+1) := by
    have c := read_corner D sph uniq e
    rcases s with s|s
    · rw [s] at c
      exact (fv (.inr c.1)).elim
    obtain ⟨i,h⟩ := WheelNeighborhood.covers (turn D sph uniq) d geo.cyclic degree s
    have eq : petal (turn D sph uniq) d (- -i) = left D e := by rw [neg_neg]; exact h
    rw [← eq] at c
    exact L.backward geo d degree profile ord (-i) c fv fw
  obtain ⟨f,ring,read,exhaust⟩ := zone_ring sph
    g (wire_inj D sph uniq) (inside D sph uniq d)
    (L.separate geo d degree profile ord) ord.long
    (fun j => (L.outermost geo d degree profile ord j).1) sectors account
  have eq : Wheel.puncture (dual D sph) d.fst = Outside D (zone D I) := by
    ext v w
    constructor
    · rintro ⟨hv,hw,e,rfl,rfl⟩
      exact outside_link sph
        (fun h => exhaust e h.1 h.2 ⟨hv,hw⟩)
    rintro ⟨_,e,t,rfl,rfl⟩
    exact ⟨(free_of_exit t).1,(free_of_exit t).2,e,rfl,rfl⟩
  rw [eq,← read]
  exact ring.planar sph g

include g in
theorem divides :
    Divides (Wheel.puncture (dual D sph) d.fst) (L.z geo d degree profile ord) :=
  (disk D sph uniq g geo L d degree profile ord).divides

end Flood

end
end FourColor.Augment.Local.Port.Height
