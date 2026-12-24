import MettapediaFourColor.LocalPortRegionRoot

/-!
# A geometric constraint on every minimal side

Keep enough edges outside the matching to touch every vertex, with
no kept edge crossing the chosen cut. Any union of dual components
joined by these kept edges gives a legal cut. For a minimal side only
the component of the root face can be present. This holds for every
choice of kept edges, including a different choice at each vertex.
-/
namespace FourColor.Augment.Local.Port.Dual.Moment.Phase.Region
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open GoertzelV24FaceOrbitIncidence GoertzelV24TwoEdgeCutMinimality
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
attribute [local instance] Classical.propDecidable
variable {V : Type} [Fintype V] [DecidableEq V] {K : SimpleGraph V} [DecidableRel K.Adj]
  {D : Data K} (sphere : BridgelessSphericalCubicMapData D.toRotationSystem) (g : Geometry K)
  {F H M C : SimpleGraph V} {p : Face D → Ink} {i j k l x y : V}
variable {d : K.Dart} {B : Face D → F2} {J : SimpleGraph V}

structure Keeps (M J : SimpleGraph V) (B : Face D → F2) : Prop where
  sub : J ≤ K \ M
  hit : ∀ i, ∃ j, J.Adj i j
  same : ∀ e : K.Dart, J.Adj e.fst e.snd → B (left D e) = B (outer D e)

include sphere g in
theorem Keeps.legal (k : Keeps M J B) : Legal D M B := by
  intro v m same
  obtain ⟨i,a⟩ := k.hit v.fst
  have t := k.sub a
  have r := around_rho D sphere g
  have u := r.three g v.adj
  have off : ¬ (free D B).Adj v.fst i := fun e =>
    (free_at (D := D) (B := B) ⟨(v.fst,i),t.1⟩).mp e
      (k.same ⟨(v.fst,i),t.1⟩ a)
  have cut := cuts sphere g B v.adj
  rcases list_three g v.adj (r.near v.adj) (r.near (r.near v.adj))
    (r.away v.adj).symm u.1.symm u.2.1.symm _ t.1 with h|h|h
  · exact (t.2 (h.symm ▸ m)).elim
  · rw [h] at off
    exact (not_not.mp (mt cut.1.mpr off)).symm.trans same.symm
  rw [h] at off
  exact not_not.mp (mt cut.2.mpr off)

include sphere g in
theorem Legal.keep (l : Legal D M B) (m : Local.Full K M) :
    Keeps M ((K \ M) \ free D B) B := by
  refine ⟨fun _ _ h => h.1,?_,fun e h => not_ne_iff.mp (mt (free_at e).mpr h.2)⟩
  intro i
  obtain ⟨j,h⟩ := m.hit i
  obtain ⟨a,b,u,v,ja,jb,ab⟩ := arms g (m.sub h)
  have na : ¬M.Adj i a := fun e => ja (m.unique h e)
  have nb : ¬M.Adj i b := fun e => jb (m.unique h e)
  by_cases e : (free D B).Adj i a
  · refine ⟨b,⟨v,nb⟩,fun f => ?_⟩
    exact ab (((legal_iff sphere g m).mp l).unique ⟨e,na⟩ ⟨f,nb⟩)
  exact ⟨a,⟨u,na⟩,e⟩

theorem Keeps.constant (k : Keeps M J B) {u v : Face D} (h : (seams D J).Reachable u v) :
    B u = B v := by
  rw [reachable_iff_reflTransGen] at h
  induction h with
  | refl => rfl
  | tail _ a ih =>
    obtain ⟨_,e,t,rfl,rfl⟩ := a
    exact ih.trans (k.same e t)

include sphere g in
theorem Small.forced (a : Small M d B) (k : Keeps M J B) (v : Face D) :
    B v = 1 ↔ (seams D J).Reachable (left D d) v := by
  let R := (seams D J).Reachable (left D d)
  let A (u : Face D) : F2 := if R u then 1 else 0
  have hit (u) : A u = 1 ↔ R u := by simp [A]
  have sub : side A ⊆ side B := by
    intro u h
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (k.constant ((hit u).mp (Finset.mem_filter.mp h).2)).symm.trans a.inside⟩
  have t : Keeps M J A := by
    refine ⟨k.sub,k.hit,?_⟩
    intro e b
    have r := across (D := D) e b
    have same : R (left D e) ↔ R (outer D e) :=
      ⟨fun p => p.trans r,fun p => p.trans r.symm⟩
    simp only [A,same]
  have o : Opens M d A := by
    refine ⟨t.legal sphere g,(hit _).mpr (.refl _),ite_eq_right ?_⟩
    intro h
    have eq := k.constant h
    rw [a.inside,a.outside] at eq
    exact one_ne_zero eq
  refine ⟨fun h => (hit v).mp ?_,fun h => (k.constant h).symm.trans a.inside⟩
  exact (Finset.mem_filter.mp (a.least A o sub (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩))).2

end
end FourColor.Augment.Local.Port.Dual.Moment.Phase.Region
