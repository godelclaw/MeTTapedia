import MettapediaFourColor.LocalPortArcRestore
import MettapediaFourColor.LocalPortFloodDivide

/-!
# The boundary of a wheel with one exposed petal on a spherical map

The division argument of LocalPortArcDivision uses only geometry
and uniqueness of the edges shared by two faces. Here the exterior
is available without a minimality hypothesis.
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
  {n k s : ℕ} [NeZero k] {O : Layout n (s + 2)} {L : Layout n k} (a : Arc.Align O L)
  (d : (dual D sph).Dart) (degree : (dual D sph).degree d.fst = n + 5)
  (profile : ∀ i : Index n, (dual D sph).degree (petal (turn D sph uniq) d (-i)) = L.width i + 4)

local notation "H" => petal (turn D sph uniq) d (-Arc.last n)
local notation "I" => Arc.hidden (dual D sph) d.fst H

theorem arc_inside (x y : V) (s : zone D I x) (t : zone D I y) :
    (Cap.inside G (zone D I)).Reachable x y := by
  obtain ⟨r,h⟩ := (wire D sph uniq).surjective d
  have l : left D r = d.fst := congrArg (fun e : (dual D sph).Dart => e.fst) h
  have hub : I d.fst := ⟨.inl rfl,(EvenWheelBoundaryReading.petal_adjacent _ _ _).ne⟩
  suffices ∀ z, zone D I z → (Cap.inside G (zone D I)).Reachable z r.snd from
    (this x s).trans (this y t).symm
  rintro z ⟨e,rfl,m⟩
  rcases m.1 with h|⟨b,u,v⟩
  · exact zone_path hub h l
  have hub' : I (left D b) := u.symm ▸ hub
  exact (zone_path m (m := e) (n := b.symm) rfl v).trans
    ((cross_edge (m := b.symm) (show I (outer D b) from
        (show outer D b = left D e from v).symm ▸ m) hub').trans
      (zone_path hub u l))

local notation "z" => L.z (geo) d degree profile a.order
local notation "b" => Arc.shrink (s := s) H z

include g in
theorem arc_divides (long : ∀ i : Fin (s + 2), i + 1 + 1 ≠ i) :
    Divides (Arc.graph (dual D sph) d.fst H) b := by
  have sectors (j : Fin (s+2)) : sector D I (b j) (b (j+1)) := by
    obtain ⟨i,ne,c⟩ := Arc.forward a (geo) d degree profile j
    obtain ⟨e,h,v,w⟩ := corner D sph uniq c
    refine ⟨e,?_,w,v⟩
    rw [h]
    exact ⟨.inr (EvenWheelBoundaryReading.petal_adjacent _ _ _),fun eq =>
      ne (neg_injective (EvenWheelBoundaryReading.petal_injective _ d (geo.cyclic) degree eq))⟩
  have account (e : G.Dart) (h : I (left D e))
      (fv : ¬I (outer D e)) (fw : ¬I (outer D (advance D e))) :
      ∃ j, outer D (advance D e) = b j ∧ outer D e = b (j+1) := by
    have c := read_corner D sph uniq e
    rcases h.1 with eq|link
    · rw [eq] at c
      have f : outer D e = H := Classical.byContradiction fun ne => fv ⟨.inr c.1,ne⟩
      have g : outer D (advance D e) = H := Classical.byContradiction fun ne => fw ⟨.inr c.2.1,ne⟩
      exact False.elim ((Corner.rotate _ (geo.triangular) c).1.ne (f.trans g.symm))
    obtain ⟨i,hi⟩ := WheelNeighborhood.covers (turn D sph uniq) d (geo.cyclic) degree link
    have eq : petal (turn D sph uniq) d (- -i) = left D e := by rw [neg_neg]; exact hi
    have ne : -i ≠ Arc.last n := fun m => h.2 (by rw [← eq,m])
    rw [← eq] at c
    exact Arc.backward a (geo) d degree profile ne c fv fw
  obtain ⟨f,ring,read,exhaust⟩ := zone_ring sph
    g (wire_inj D sph uniq) (arc_inside D sph uniq (n := n) d)
    (Arc.distinct a (geo) d degree profile) long
    (Arc.off a (geo) d degree profile) sectors account
  have eq : Arc.graph (dual D sph) d.fst H = Outside D (zone D I) := by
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
