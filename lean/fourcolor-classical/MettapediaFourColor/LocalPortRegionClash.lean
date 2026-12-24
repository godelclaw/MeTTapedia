import MettapediaFourColor.LocalPortRegionLargest

/-!
# A sharp condition for simultaneous requests

If an edge of F has an unpinned incident region, its two incident
faces make opposite requests. Either request can be answered, but
a single partner cannot answer both.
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
namespace Bank
variable {d : K.Dart} {B E J : Face D → F2} {u v : Face D} {N : SimpleGraph V}

include sphere g in
theorem possible (h : Sheet D F d N B) :
    (∃ M E, Sheet D F d M E ∧ E u = 0) ↔ B u = 0 ∨ ¬ PinnedAt D F d u := by
  constructor
  · rintro ⟨_,_,p,a⟩
    exact or_iff_not_imp_left.mpr fun n b => n ((h.fixed sphere g p b).trans a)
  rintro (a|b)
  · exact ⟨_,_,h,a⟩
  let J := fun v => if (seams D F).Reachable u v then B u else 0
  have keep (v) (a : PinnedAt D F d v) : J v = 0 :=
    ite_eq_right (fun k => b (a.along (Reachable.symm k)))
  have c : Change D F d J := by
    refine ⟨?_,keep _ (.inl (.refl _)),keep _ (.inr (.inl (.refl _))),
      keep _ (.inr (.inr (.refl _)))⟩
    intro x y e
    have eq : (seams D F).Reachable u x ↔ (seams D F).Reachable u y :=
      ⟨(·.trans e),(·.trans e.symm)⟩
    simp only [J,eq]
  refine ⟨_,_,c.repaint sphere g h,?_⟩
  rw [Pi.add_apply,show J u = B u from ite_eq_left (Reachable.refl _)]
  exact (show ∀ x : F2, x+x = 0 by decide) _

include sphere g in
theorem largest_iff (h : Sheet D F d N B) :
    (∃ M E, Sheet D F d M E ∧ Largest D F d E) ↔ Separate D F d := by
  refine ⟨?_,fun a => a.maximize sphere g h⟩
  rintro ⟨M,E,p,b⟩
  have low (v : Face D) (n : ¬ PinnedAt D F d v) : E v = 0 := by
    obtain ⟨_,_,q,a⟩ := (possible sphere g (u := v) h).mpr (.inr n)
    exact b q v a
  apply Separate.of_edges
  intro e t
  by_contra miss
  have a := low _ miss
  have r := low (outer D e) (fun u => miss (u.along (across e t).symm))
  have same := (p.read e).mpr (a.trans r.symm)
  rcases (dart_edge_eq_iff _ _).mp ((p.partner.shared _ _).mp ⟨t,same⟩) with rfl|rfl
  · exact zero_ne_one (a.symm.trans p.base)
  exact zero_ne_one (a.symm.trans p.reverse.base)

end Bank

end
end FourColor.Augment.Local.Port.Dual.Moment.Phase.Region
