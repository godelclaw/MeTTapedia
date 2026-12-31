import MettapediaFourColor.ShoreSight

/-!
# An arbitrary connected side of a chordless cycle in the reference geometry

The disk theorem needs reachability of the removed zone. Propagation
through any connected set of faces suffices, including arbitrarily
deep interiors.
-/
namespace FourColor.Augment.Local.Port.Dual.Moment.RingCut
open Region Native
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open GoertzelV24FaceOrbitIncidence GoertzelV24TwoEdgeCutMinimality
open MinimalExceptionalEmbedding (graph rotation)
open FourColor.Augment.Local.Port.Wheel.Native ExceptionalCoreOrientation

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
attribute [local instance] Classical.propDecidable
attribute [-instance]
  GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype

local instance cutNeighbours {W : Type*} [Finite W] (H : SimpleGraph W) (v : W) :
    Fintype (H.neighborSet v) := Fintype.ofFinite _

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  (D : Data G) (sm : GraphBackedVertexMinimalTaitCounterexample D)
  {k : ℕ} [NeZero k] {z : Fin k → Face D} {x y h : Face D}

theorem zone_connected {I : Face D → Prop} (solid : Solid (graph D sm) {v | I v})
    (u v : V) (s : zone D I u) (t : zone D I v) :
    (Cap.inside G (zone D I)).Reachable u v := by
  obtain ⟨m,rfl,hm⟩ := s
  obtain ⟨n,rfl,hn⟩ := t
  let P (x : Face D) := ∀ b : G.Dart, left D b = x →
    (Cap.inside G (zone D I)).Reachable m.snd b.snd
  have start : P (left D m) := fun _ h => zone_path hm rfl h
  have step : ∀ ⦃i j⦄, I i → I j → (graph D sm).Adj i j → P i → P j := by
    rintro i j hi hj ⟨d,l,r⟩ f b h
    change left D d = i at l
    change outer D d = j at r
    have a : I (left D d) := l.symm ▸ hi
    have w : I (outer D d) := r.symm ▸ hj
    exact (f d l).trans ((cross_edge a w).trans (zone_path hj r h))
  exact solid P step hm hn start n rfl

theorem connected_disk {I : Face D → Prop} (solid : Solid (graph D sm) {v | I v})
    (inj : Function.Injective z) (long : ∀ i : Fin k, i + 1 + 1 ≠ i)
    (far : ∀ i, ¬I (z i))
    (list : ∀ i, ∃ v, I v ∧ Corner (rotation D sm) v (z (i+1)) (z i))
    (account : ∀ v s t, I v → ¬I s → ¬I t → Corner (rotation D sm) v t s →
        ∃ i, z i = s ∧ z (i+1) = t) :
    PlanarCuts (erase (graph D sm) I) z := by
  have sectors (j : Fin k) : sector D I (z j) (z (j+1)) := by
    obtain ⟨v,hv,c⟩ := list j
    obtain ⟨m,l,r,s⟩ := Wheel.Native.corner D sm c
    exact ⟨m,l.symm ▸ hv,s,r⟩
  have cover (m : G.Dart) (s : I (left D m))
      (fv : ¬I (outer D m)) (fw : ¬I (outer D (advance D m))) :
      ∃ j, outer D (advance D m) = z j ∧ outer D m = z (j+1) := by
    obtain ⟨j,l,r⟩ := account _ _ _ s fw fv (read_corner D sm m)
    exact ⟨j,l.symm,r.symm⟩
  obtain ⟨f,ring,read,exhaust⟩ := zone_ring sm.toBridgelessSphericalCubicMapData
    (geometry_of_minimal D sm) (Crown.Native.simple D sm) (zone_connected D sm (I := I) solid)
    inj long far sectors cover
  have eq : erase (graph D sm) I = Outside D (zone D I) := by
    ext v w
    constructor
    · rintro ⟨hv,hw,m,rfl,rfl⟩
      exact outside_link sm.toBridgelessSphericalCubicMapData
        (fun a => exhaust m a.1 a.2 ⟨hv,hw⟩)
    rintro ⟨_,m,t,rfl,rfl⟩
    exact ⟨(free_of_exit t).1,(free_of_exit t).2,m,rfl,rfl⟩
  rw [eq,← read]
  exact ring.planar sm.toBridgelessSphericalCubicMapData (geometry_of_minimal D sm)

theorem disk (A B : Set (Face D)) (s : Fence (graph D sm) A B z)
    (c : Solid (graph D sm) A) (o : Oriented (rotation D sm) A B z) :
    PlanarCuts (erase (graph D sm) (· ∈ A)) z := by
  have tri := (geometry D sm).triangular
  exact connected_disk D sm (I := (· ∈ A)) c s.dist s.width (fun i => (s.outside i).1)
    (o.list tri) (fun _ _ _ => o.account tri s)

theorem disk_or_back (A B : Set (Face D)) (s : Fence (graph D sm) A B z)
    (c : Solid (graph D sm) A) (i) (p : Site (graph D sm) A B (z i)) :
    PlanarCuts (erase (graph D sm) (· ∈ A)) z ∨
    PlanarCuts (erase (graph D sm) (· ∈ A)) (back z) := by
  have g := geometry D sm
  rcases s.directed g.cyclic g.triangular i p with a|b
  · exact .inl (disk D sm _ _ s c a)
  exact .inr (disk D sm _ _ s.back c (b.back g.triangular))

end
end FourColor.Augment.Local.Port.Dual.Moment.RingCut
