import MettapediaFourColor.LocalPortRegionFacial

/-!
# Which spare circuits obstruct simultaneous saturation?

Each spare edge can be taken or omitted. Thus at least one of its
two sides is unpinned. If unpinned regions are singletons, this
face lies opposite the matching at both ends of the edge.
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
theorem Separate.pins (z : Separate D F d) (q : Partner K F N d.fst d.snd)
    (a : K.Dart) (m : F.Adj a.fst a.snd) : PinnedAt D F d (left D a) := by
  by_contra n
  obtain ⟨B,h⟩ := sheet sphere g q
  have t := (h.read a).mpr (congrArg B (z n (across a m)))
  rcases (dart_edge_eq_iff _ _).mp ((q.shared _ _).mp ⟨m,t⟩) with rfl|rfl
  · exact n (.inl (.refl _))
  exact n (.inl (across _ q.mark.1))

include sphere g in
theorem Separate.opposite (z : Separate D F d) (q : Partner K F N d.fst d.snd)
    (a : K.Dart) (m : F.Adj a.fst a.snd) (e : K.Adj a.fst j)
    (n : ¬ PinnedAt D F d u)
    (side : u = left D ⟨(_, j), e⟩ ∨ u = outer D ⟨(_, j), e⟩) : tip D a = u := by
  obtain ⟨x,y,hx,hy,tri,first,second,third,last⟩ := sides_at sphere g a
  have l : left D a ≠ u := fun h => n (h ▸ z.pins sphere g q a m)
  have r : outer D a ≠ u := fun h => n (h ▸ z.pins sphere g q a.symm m.symm)
  rcases tri j e with b|b|b
  · have c : (⟨(_, j), e⟩ : K.Dart) = a := Dart.ext _ _ (Prod.ext rfl b)
    rw [c] at side
    exact (side.elim (fun t => l t.symm) (fun t => r t.symm)).elim
  · have c : (⟨(_, j), e⟩ : K.Dart) = x := Dart.ext _ _ (Prod.ext hx.symm b)
    rw [c,first,second] at side
    exact (side.resolve_left (Ne.symm r)).symm
  have c : (⟨(_, j), e⟩ : K.Dart) = y := Dart.ext _ _ (Prod.ext hy.symm b)
  rw [c,third,last] at side
  exact (side.resolve_right (Ne.symm l)).symm

include sphere g in
theorem Separate.facial (z : Separate D F d) (q : Partner K F N d.fst d.snd) :
    Facial D F d := by
  intro a b f t free e
  have l := fun r => free (.inl r)
  have r := fun r => free (.inr r)
  obtain ⟨H,h,_,off⟩ := q.spare g e l r
  obtain ⟨M,k,on⟩ := q.take_edge g e l r
  obtain ⟨B,p⟩ := sheet sphere g h
  obtain ⟨E,s⟩ := sheet sphere g k
  let c : K.Dart := ⟨(a.fst,b.fst),e.1⟩
  by_cases n : PinnedAt D F d (left D c)
  · have no : ¬ PinnedAt D F d (outer D c) := by
      intro u
      apply off
      apply (p.read c).mpr
      exact (p.fixed sphere g s n).trans (((s.read c).mp on).trans (p.fixed sphere g s u).symm)
    exact (z.opposite sphere g q a f e.1 no (.inr rfl)).trans
      (z.opposite sphere g q b t e.1.symm no (.inl rfl)).symm
  exact (z.opposite sphere g q a f e.1 n (.inl rfl)).trans
    (z.opposite sphere g q b t e.1.symm n (.inr rfl)).symm

include sphere g in
theorem facial_iff (p : Sheet D F d N B) :
    Facial D F d ↔ ∃ M E, Sheet D F d M E ∧ Largest D F d E := by
  rw [largest_iff sphere g p]
  exact ⟨fun h => h.separate sphere g p.partner.first p.partner.mark.1,
    fun z => z.facial sphere g p.partner⟩

end Bank

end
end FourColor.Augment.Local.Port.Dual.Moment.Phase.Region
