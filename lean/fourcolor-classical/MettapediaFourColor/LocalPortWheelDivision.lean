import MettapediaFourColor.LocalPortBypass
import MettapediaFourColor.LocalPortDeploy
import MettapediaFourColor.ActualDualContract

/-!
# Realising a change of boundary colours around a native wheel

Each slot corresponds to a real dart crossing the perimeter. The
outside graph of this cut is exactly the graph left after isolating
the centre and its neighbours. Thus the abstract strategy runs on
the actual exterior, even when it contains extra edges.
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

local instance shellNeighbours {W : Type*} [Finite W] (H : SimpleGraph W) (v : W) :
    Fintype (H.neighborSet v) := Fintype.ofFinite _

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  (D : Data G) (sm : GraphBackedVertexMinimalTaitCounterexample D)
  {n k : ℕ} [NeZero k] (L : Layout n k) (d : (graph D sm).Dart)
  (degree : (graph D sm).degree d.fst = n + 5)
  (profile : ∀ i : Index n, (graph D sm).degree (petal (rotation D sm) d (-i)) = L.width i + 4)
  (ord : L.Ordered)

theorem geometry : WheelGeometricDomain.Data (rotation D sm) where
  cyclic := cyclic D sm
  triangular := triangular D sm
  triangle_facial := fun _ _ _ => triangle_facial D sm
  four_cycle_chord := fun _ _ _ _ => ExceptionalCoreInduced.four_cycle_chord D sm
  five_filling := InducedFiveCycleFilling.common_neighbor D sm
  minimum_degree := EvenWheelHatPaths.minimum_degree D sm

theorem read_corner (e : G.Dart) :
    Corner (rotation D sm) (left D e) (outer D e) (outer D (advance D e)) := by
  let δ := Crown.Native.dual D sm
  have t : (rotation D sm).vertexRotation (δ e) = δ (advance D e) :=
    ActualDualRotation.data_step D.toRotationSystem sm.facesTwoSided
      (pairwiseUniqueSharedInteriorEdges D sm) e
  have a : (graph D sm).Adj (left D e) (outer D (advance D e)) := by
    exact ⟨advance D e,advance_left e,rfl⟩
  refine ⟨(δ e).adj,a,t.trans ?_⟩
  exact SimpleGraph.Dart.ext _ _ (Prod.ext (advance_left e) rfl)

abbrev region (v : Face D) := v ∈ core (graph D sm) d.fst

theorem inside (x y : V) (s : zone D (region D sm d) x)
    (t : zone D (region D sm d) y) :
    (Cap.inside G (zone D (region D sm d))).Reachable x y := by
  obtain ⟨r,h⟩ := (Crown.Native.dual D sm).surjective d
  have l : left D r = d.fst := congrArg (fun e : (graph D sm).Dart => e.fst) h
  have hub : d.fst ∈ core (graph D sm) d.fst := .inl rfl
  suffices ∀ z, zone D (region D sm d) z →
      (Cap.inside G (zone D (region D sm d))).Reachable z r.snd from
    (this x s).trans (this y t).symm
  rintro z ⟨e,rfl,a|⟨b,u,v⟩⟩
  · exact zone_path hub a l
  have m : left D e ∈ core (graph D sm) d.fst := .inr ⟨b,u,v⟩
  have hub' : left D b ∈ core (graph D sm) d.fst := .inl u
  exact (zone_path m (m := e) (n := b.symm) rfl v).trans
    ((cross_edge (m := b.symm) (show outer D b ∈ core (graph D sm) d.fst from
      .inr ⟨b,u,rfl⟩) hub').trans (zone_path hub u l))

theorem divides :
    Divides (puncture (graph D sm) d.fst) (L.z (geometry D sm) d degree profile ord) := by
  let I := region D sm d
  let z := L.z (geometry D sm) d degree profile ord
  have sectors (j : Fin k) : sector D I (z j) (z (j+1)) := by
    obtain ⟨i,c⟩ := L.forward (geometry D sm) d degree profile ord j
    obtain ⟨e,h,v,w⟩ := corner D sm c
    refine ⟨e,?_,w,v⟩
    rw [h]
    exact .inr (EvenWheelBoundaryReading.petal_adjacent (rotation D sm) d (-i))
  have account (e : G.Dart) (s : I (left D e))
      (fv : ¬I (outer D e)) (fw : ¬I (outer D (advance D e))) :
      ∃ j, outer D (advance D e) = z j ∧ outer D e = z (j+1) := by
    have c := read_corner D sm e
    rcases s with s|s
    · rw [s] at c
      exact (fv (.inr c.1)).elim
    obtain ⟨i,h⟩ := WheelNeighborhood.covers (rotation D sm) d (cyclic D sm) degree s
    have eq : petal (rotation D sm) d (- -i) = left D e := by rw [neg_neg]; exact h
    rw [← eq] at c
    exact L.backward (geometry D sm) d degree profile ord (-i) c fv fw
  obtain ⟨f,ring,read,exhaust⟩ := zone_ring sm.toBridgelessSphericalCubicMapData
    (geometry_of_minimal D sm) (Crown.Native.simple D sm) (inside D sm d)
    (L.separate (geometry D sm) d degree profile ord) ord.long
    (fun j => (L.outermost (geometry D sm) d degree profile ord j).1) sectors account
  have eq : puncture (graph D sm) d.fst = Outside D (zone D I) := by
    ext v w
    constructor
    · rintro ⟨hv,hw,e,rfl,rfl⟩
      exact outside_link sm.toBridgelessSphericalCubicMapData
        (fun h => exhaust e h.1 h.2 ⟨hv,hw⟩)
    rintro ⟨_,e,t,rfl,rfl⟩
    exact ⟨(free_of_exit t).1,(free_of_exit t).2,e,rfl,rfl⟩
  rw [eq,← read]
  exact ring.divides sm.toBridgelessSphericalCubicMapData (geometry_of_minimal D sm)

include degree profile ord in
theorem finish {T : Set (Index n)} (allow : L.Allowed T) (solve : L.Solves T)
    (supply : Supply (graph D sm) d.fst) : False := by
  obtain ⟨_,_,_,_,_,full,_⟩ := L.deploy (geometry D sm) d degree profile ord allow solve
    (divides D sm L d degree profile ord) supply
  apply ActualDualContract.not_colorable D sm
  refine ⟨fun e => full e.fst, fun e same => full.valid e.adj same.symm, ?_⟩
  exact fun e => congrArg full ((rotation D sm).vertexRotation_fst e)

end
end FourColor.Augment.Local.Port.Wheel.Native
