import MettapediaFourColor.LocalPortArcRestore
import MettapediaFourColor.LocalPortWheelDivision

/-!
# The actual exterior when one petal stays in place

On the cubic sphere remove the triangles incident with the hub
and with the petals being replaced. The cut is exactly the shortened
boundary. All binary separators come from the same exterior.
-/
namespace FourColor.Augment.Local.Port.Wheel.Native

open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open GoertzelV24FaceOrbitIncidence GoertzelV24TwoEdgeCutMinimality
open GoertzelV24MinimalFaceIntersections
open MinimalExceptionalEmbedding (graph rotation cyclic triangular triangle_facial)
open FourColor.Augment.Local.Port.Dual ExceptionalCoreOrientation ExceptionalOverlap
open EvenWheelBoundaryReading (Index)
open EvenWheelNativeRepair (Exterior exterior free attach hats)
open EvenWheelBoundaryReading (petal)

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
attribute [local instance] Classical.propDecidable
attribute [-instance]
  GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype

local instance arcNeighbours {W : Type*} [Finite W] (H : SimpleGraph W) (v : W) :
    Fintype (H.neighborSet v) := Fintype.ofFinite _

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  (D : Data G) (sm : GraphBackedVertexMinimalTaitCounterexample D)
  {n k s : ℕ} [NeZero k] {O : Layout n (s + 2)} {L : Layout n k} (a : Arc.Align O L)
  (d : (graph D sm).Dart) (degree : (graph D sm).degree d.fst = n + 5)
  (profile : ∀ i : Index n, (graph D sm).degree (petal (rotation D sm) d (-i)) = L.width i + 4)

local notation "H" => petal (rotation D sm) d (-Arc.last n)
local notation "I" => Arc.hidden (graph D sm) d.fst H

theorem arc_inside (x y : V) (s : zone D I x) (t : zone D I y) :
    (Cap.inside G (zone D I)).Reachable x y := by
  obtain ⟨r,h⟩ := (Crown.Native.dual D sm).surjective d
  have l : left D r = d.fst := congrArg (fun e : (graph D sm).Dart => e.fst) h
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

local notation "z" => L.z (geometry D sm) d degree profile a.order
local notation "b" => Arc.shrink (s := s) H z

theorem arc_divides (long : ∀ i : Fin (s + 2), i + 1 + 1 ≠ i) :
    Divides (Arc.graph (graph D sm) d.fst H) b := by
  have sectors (j : Fin (s+2)) : sector D I (b j) (b (j+1)) := by
    obtain ⟨i,ne,c⟩ := Arc.forward a (geometry D sm) d degree profile j
    obtain ⟨e,h,v,w⟩ := corner D sm c
    refine ⟨e,?_,w,v⟩
    rw [h]
    exact ⟨.inr (EvenWheelBoundaryReading.petal_adjacent _ _ _),fun eq =>
      ne (neg_injective (EvenWheelBoundaryReading.petal_injective _ d (cyclic D sm) degree eq))⟩
  have account (e : G.Dart) (h : I (left D e))
      (fv : ¬I (outer D e)) (fw : ¬I (outer D (advance D e))) :
      ∃ j, outer D (advance D e) = b j ∧ outer D e = b (j+1) := by
    have c := read_corner D sm e
    rcases h.1 with eq|link
    · rw [eq] at c
      have f : outer D e = H := Classical.byContradiction fun ne => fv ⟨.inr c.1,ne⟩
      have g : outer D (advance D e) = H := Classical.byContradiction fun ne => fw ⟨.inr c.2.1,ne⟩
      exact False.elim ((Corner.rotate _ (triangular D sm) c).1.ne (f.trans g.symm))
    obtain ⟨i,hi⟩ := WheelNeighborhood.covers (rotation D sm) d (cyclic D sm) degree link
    have eq : petal (rotation D sm) d (- -i) = left D e := by rw [neg_neg]; exact hi
    have ne : -i ≠ Arc.last n := fun m => h.2 (by rw [← eq,m])
    rw [← eq] at c
    exact Arc.backward a (geometry D sm) d degree profile ne c fv fw
  obtain ⟨f,ring,read,exhaust⟩ := zone_ring sm.toBridgelessSphericalCubicMapData
    (geometry_of_minimal D sm) (Crown.Native.simple D sm) (arc_inside D sm (n := n) d)
    (Arc.distinct a (geometry D sm) d degree profile) long
    (Arc.off a (geometry D sm) d degree profile) sectors account
  have eq : Arc.graph (graph D sm) d.fst H = Outside D (zone D I) := by
    ext v w
    constructor
    · rintro ⟨hv,hw,e,rfl,rfl⟩
      exact outside_link sm.toBridgelessSphericalCubicMapData
        (fun h => exhaust e h.1 h.2 ⟨hv,hw⟩)
    rintro ⟨_,e,t,rfl,rfl⟩
    exact ⟨(free_of_exit t).1,(free_of_exit t).2,e,rfl,rfl⟩
  rw [eq,← read]
  exact ring.divides sm.toBridgelessSphericalCubicMapData (geometry_of_minimal D sm)

include a degree profile in
theorem arc_finish {T} (t : Arc.Allowed O T) (solve : Arc.Solves O T)
    (long : ∀ i : Fin (s + 2), i + 1 + 1 ≠ i) (supply : Supply (graph D sm) d.fst) : False := by
  obtain ⟨_,_,_,_,_,full,_⟩ := Arc.run a (geometry D sm) d degree profile t solve
    (arc_divides D sm a d degree profile long) supply
  apply ActualDualContract.not_colorable D sm
  refine ⟨fun e => full e.fst, fun e same => full.valid e.adj same.symm, ?_⟩
  exact fun e => congrArg full ((rotation D sm).vertexRotation_fst e)

end
end FourColor.Augment.Local.Port.Wheel.Native
