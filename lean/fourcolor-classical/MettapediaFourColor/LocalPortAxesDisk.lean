import MettapediaFourColor.LocalPortReflectionSupply
import MettapediaFourColor.LocalPortFloodDivide

/-!
# Actual cuts for a star on a sphere with no minimality hypothesis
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

variable {k : ℕ} [NeZero k] {z : Fin k → Face D} {x y h : Face D}

theorem connected {I : Face D → Prop} (hu : I h) (e : (dual D sph).Adj h y)
    (star : ∀ i, I i → i = h ∨ (dual D sph).Adj h i)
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

include g

theorem planar_disk {I : Face D → Prop} (hu : I h) (e : (dual D sph).Adj h y)
    (star : ∀ i, I i → i = h ∨ (dual D sph).Adj h i)
    (inj : Function.Injective z) (long : ∀ i : Fin k, i + 1 + 1 ≠ i)
    (far : ∀ i, ¬I (z i))
    (list : ∀ i, ∃ v, I v ∧ Corner (Port.Height.Flood.turn D sph uniq) v (z (i+1)) (z i))
    (account : ∀ v s t, I v → ¬I s → ¬I t → Corner (Port.Height.Flood.turn D sph uniq) v t s →
        ∃ i, z i = s ∧ z (i+1) = t) :
    PlanarCuts (erase (dual D sph) I) z := by
  have sectors (j : Fin k) : sector D I (z j) (z (j+1)) := by
    obtain ⟨v,hv,c⟩ := list j
    obtain ⟨m,l,r,s⟩ := corner D sph uniq c
    exact ⟨m,l.symm ▸ hv,s,r⟩
  have cover (m : G.Dart) (s : I (left D m))
      (fv : ¬I (outer D m)) (fw : ¬I (outer D (advance D m))) :
      ∃ j, outer D (advance D m) = z j ∧ outer D m = z (j+1) := by
    obtain ⟨j,l,r⟩ := account _ _ _ s fw fv (read_corner D sph uniq m)
    exact ⟨j,l.symm,r.symm⟩
  obtain ⟨f,ring,read,exhaust⟩ := zone_ring sph g (wire_inj D sph uniq)
    (connected D sph hu e star)
    inj long far sectors cover
  have eq : erase (dual D sph) I = Outside D (zone D I) := by
    ext v w
    constructor
    · rintro ⟨hv,hw,m,rfl,rfl⟩
      exact outside_link sph
        (fun a => exhaust m a.1 a.2 ⟨hv,hw⟩)
    rintro ⟨_,m,t,rfl,rfl⟩
    exact ⟨(free_of_exit t).1,(free_of_exit t).2,m,rfl,rfl⟩
  rw [eq,← read]
  exact ring.planar sph g


theorem at_hub (r : RimAt (Port.Height.Flood.turn D sph uniq) h z)
    (long : ∀ i : Fin k, i + 1 + 1 ≠ i) :
    Divides (erase (dual D sph) (· = h)) z := by
  refine (planar_disk D sph uniq g (I := (· = h)) rfl (r.spoke 0)
    (fun i a => .inl a) r.dist long (fun i => (r.spoke i).symm.ne)
    (fun i => ⟨h,rfl,r.order i⟩) ?_).divides
  rintro _ _ _ rfl _ _ c
  exact r.account c

include geo in
theorem at_triangle {b : Fin 7 → Face D}
    (f : Triangle.Rows (Port.Height.Flood.turn D sph uniq) x y h b) :
    Triangle.Disks (dual D sph) x y h b := by
  refine ⟨?_,at_hub D sph uniq g f.a (by decide),at_hub D sph uniq g f.b' (by decide),
    at_hub D sph uniq g f.c (by decide),at_hub D sph uniq g (f.c.add 2) (by decide)⟩
  refine (planar_disk D sph uniq g (h := h) (.inr (.inr rfl)) (f.c.spoke 0) ?_
    (f.distinct geo) (by decide) f.far f.sector (fun _ _ _ => f.account)).divides
  rintro _ (rfl|rfl|rfl)
  · exact .inr (f.c.spoke 0)
  · exact .inr (f.c.spoke 1)
  exact .inl rfl

end
end Sphere
end FourColor.Augment.Local.Straight
