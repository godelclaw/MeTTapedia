import MettapediaFourColor.LocalPortRegionLoop

/-!
# Two tests locate every possible opening at once

If the marked ends are on different complementary circuits, test the
two circuit boundaries. A dart passes both corner tests exactly when
it can be the new common edge of a pair retaining the first matching.
This is also exactly when it passes every missed demand.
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
variable {d : K.Dart} {q : Face D → Ink}

include sphere g in
theorem different (m : Local.Full K M) (s : Flat D M p) :
    Exceptional D d p ↔ M.Adj d.fst d.snd ∧
      loadAt D M p d.fst ≠ loadAt D M p d.snd := by
  have h (e : M.Adj d.fst d.snd) :
      loadAt D M p d.fst ≠ loadAt D M p d.snd ↔
      p (corner D d.fst d.snd d.adj) ≠ p (corner D d.snd d.fst d.adj.symm) := by
    rw [corner_sum sphere g m s e,corner_sum sphere g m s e.symm,s.same d.adj e,
      ne_eq,add_right_inj]
  exact ⟨fun a => ⟨a.required sphere g m s,(h (a.required sphere g m s)).mpr a.2⟩,
    fun ⟨e,z⟩ => ⟨s d e,(h e).mp z⟩⟩

include sphere g in
theorem Loop.touches (b : Loop D M x p) (m : Local.Full K M) (e : Exceptional D d p) :
    (K \ M).Reachable x d.fst ∨ (K \ M).Reachable x d.snd := by
  have w := ((different sphere g m b.flat).mp e).2
  by_contra! h
  exact w (by rw [b.load sphere g m,b.load sphere g m,ite_eq_right h.1,ite_eq_right h.2])

include sphere g in
theorem two_loops (t : Partner K M H x y) (apart : ¬ (K \ M).Reachable x y)
    (b : Loop D M x p) (c : Loop D M y q) :
    Site K M d.fst d.snd ↔ Exceptional D d p ∧ Exceptional D d q := by
  constructor
  · rintro ⟨_,u⟩
    exact ⟨missed sphere g u (b.demand sphere g t apart) b.flat,
      missed sphere g u (c.demand sphere g t.rev (fun h => apart h.symm)) c.flat⟩
  rintro ⟨a,h⟩
  refine (t.sites g apart).mpr ⟨a.required sphere g t.first b.flat,?_⟩
  rcases b.touches sphere g t.first a with i|i <;>
    rcases c.touches sphere g t.first h with j|j
  · exact (apart (i.trans j.symm)).elim
  · exact .inl ⟨i,j⟩
  · exact .inr ⟨i,j⟩
  exact (apart (i.trans j.symm)).elim

include sphere g in
theorem site_iff (t : Partner K M H x y) (apart : ¬ (K \ M).Reachable x y) :
    Site K M d.fst d.snd ↔ ∀ r, Demand D r → Flat D M r → Exceptional D d r := by
  constructor
  · rintro ⟨_,v⟩ _ a s
    exact missed sphere g v a s
  intro u
  obtain ⟨p,b⟩ := loop_exists sphere g t.first x
  obtain ⟨q,c⟩ := loop_exists sphere g t.first y
  exact (two_loops sphere g t apart b c).mpr
    ⟨u p (b.demand sphere g t apart) b.flat,
      u q (c.demand sphere g t.rev (fun h => apart h.symm)) c.flat⟩


end
end FourColor.Augment.Local.Port.Dual.Moment.Phase.Region
