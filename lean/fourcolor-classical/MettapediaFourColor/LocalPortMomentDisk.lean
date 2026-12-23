import MettapediaFourColor.LocalPortMomentDistinct
import MettapediaFourColor.LocalPortReflect

/-!
# Opening a star of faces in the actual spherical map

The removed set may be any star with the stated boundary.
Each boundary edge is accounted for by a corner pointing out of
the removed set. Every link on the exterior survives, including
possible chords between the boundary vertices.
-/
namespace FourColor.Augment.Local.Port.Dual.Moment.Native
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

local instance momentNeighbours {W : Type*} [Finite W] (H : SimpleGraph W) (v : W) :
    Fintype (H.neighborSet v) := Fintype.ofFinite _

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  (D : Data G) (sm : GraphBackedVertexMinimalTaitCounterexample D)
  {k : ℕ} [NeZero k] {z : Fin k → Face D} {x y h : Face D}

theorem connected {I : Face D → Prop} (hu : I h) (e : (graph D sm).Adj h y)
    (star : ∀ i, I i → i = h ∨ (graph D sm).Adj h i)
    (u v : V) (s : zone D I u) (t : zone D I v) :
    (Cap.inside G (zone D I)).Reachable u v := by
  obtain ⟨r,l,_⟩ := e
  suffices ∀ z, zone D I z → (Cap.inside G (zone D I)).Reachable z r.snd from
    (this u s).trans (this v t).symm
  rintro z ⟨m,rfl,hm⟩
  rcases star _ hm with a|⟨b,i,j⟩
  · exact zone_path hu a l
  change outer D b = left D m at j
  change left D b = h at i
  have hb : I (outer D b) := j.symm ▸ hm
  have ha : I (left D b) := i.symm ▸ hu
  exact (zone_path hm (m := m) (n := b.symm) rfl j).trans
    ((cross_edge (m := b.symm) hb ha).trans (zone_path hu i l))

theorem planar_disk {I : Face D → Prop} (hu : I h) (e : (graph D sm).Adj h y)
    (star : ∀ i, I i → i = h ∨ (graph D sm).Adj h i)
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
    (geometry_of_minimal D sm) (Crown.Native.simple D sm) (connected D sm hu e star)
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

theorem divides {I : Face D → Prop} (hu : I h) (e : (graph D sm).Adj h y)
    (star : ∀ i, I i → i = h ∨ (graph D sm).Adj h i)
    (inj : Function.Injective z) (long : ∀ i : Fin k, i + 1 + 1 ≠ i)
    (far : ∀ i, ¬I (z i))
    (list : ∀ i, ∃ v, I v ∧ Corner (rotation D sm) v (z (i+1)) (z i))
    (account : ∀ v s t, I v → ¬I s → ¬I t → Corner (rotation D sm) v t s →
        ∃ i, z i = s ∧ z (i+1) = t) :
    Divides (erase (graph D sm) I) z := by
  exact (planar_disk D sm hu e star inj long far list account).divides

theorem rim_disk (r : RimAt (rotation D sm) h z) (long : ∀ i : Fin k, i + 1 + 1 ≠ i) :
    Divides (erase (graph D sm) (· = h)) z := by
  refine divides D sm (I := (· = h)) rfl (r.spoke 0) (fun i a => .inl a) r.dist long
    (fun i => (r.spoke i).symm.ne) (fun i => ⟨h,rfl,r.order i⟩) ?_
  rintro _ _ _ rfl _ _ c
  exact r.account c

theorem triangle_disk {b : Fin 7 → Face D} (r : Triangle.Rows (rotation D sm) x y h b) :
    Divides (erase (graph D sm) (Triangle.inside x y h)) b := by
  refine divides D sm (h := h) (.inr (.inr rfl)) (r.c.spoke 0) ?_
    (r.distinct (geometry D sm)) (by decide +kernel) r.far r.sector
    (fun _ _ _ => r.account)
  rintro _ (rfl|rfl|rfl)
  · exact .inr (r.c.spoke 0)
  · exact .inr (r.c.spoke 1)
  exact .inl rfl

end
end FourColor.Augment.Local.Port.Dual.Moment.Native
