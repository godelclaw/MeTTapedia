import MettapediaFourColor.LocalPortRegionExchange

/-!
# A detour of length five

For a pair meeting on xy, look along x-a-b-c-d-y. Neither end edge
can belong to the pair. Cubicity forces ab and cd to occur in the
union. If these two edges belong to different components, we can
choose independently which matching takes each of them. The other
matching then misses the entire detour.
-/
namespace FourColor.Augment.Local.Port.Dual.Moment.Phase.Region.Cut
open SimpleGraph
noncomputable section
set_option backward.isDefEq.respectTransparency false
variable {V : Type} {K F H M N L J : SimpleGraph V} {S : V → Prop} {x y : V} {b : Bool}

open Mettapedia.GraphTheory.FourColor
variable {a c d i j : V} [Fintype V] [DecidableRel K.Adj]

theorem next_in (p : Partner K F H x y) (g : Geometry K)
    (xa : K.Adj x a) (ai : K.Adj a i) (ay : a ≠ y) (xi : x ≠ i) :
    (F ⊔ H).Adj a i := by
  obtain ⟨u,f⟩ := p.first.hit a
  obtain ⟨v,h⟩ := p.second.hit a
  have xu : x ≠ u := by rintro rfl; exact (p.off_arm xa ay).2 f.symm
  have xv : x ≠ v := by rintro rfl; exact (p.symm.off_arm xa ay).2 h.symm
  have uv : u ≠ v := by rintro rfl; exact (p.off_other f xa.ne.symm ay).2 h
  rcases (list_three g xa.symm (p.first.sub f) (p.second.sub h) xu xv uv i ai).resolve_left xi.symm
    with rfl|rfl
  · exact Or.inl f
  exact Or.inr h

omit [Fintype V] [DecidableRel K.Adj] in
theorem spare (p : Partner K F H x y) (xa : K.Adj x a) (ai : K.Adj a i)
    (ay : a ≠ y) (h : S a ↔ F.Adj a i) (whole : Whole F H S) :
    (K \ sew S H F).Adj a i := by
  refine ⟨ai,?_⟩
  rintro (⟨t,z⟩|⟨t,z⟩)
  · have u : S a := t.elim id fun e => whole (Adj.reachable (G := F ⊔ H) (Or.inr z.symm)) e
    exact (p.off_other (h.mp u) xa.ne.symm ay).2 z
  exact t (.inl (h.mpr z))

theorem detour (p : Partner K F H x y) (g : Geometry K)
    (xa : K.Adj x a) (ai : K.Adj a i) (ic : K.Adj i c) (cd : K.Adj c d) (yd : K.Adj y d)
    (ay : a ≠ y) (dx : d ≠ x) (xi : x ≠ i) (yc : y ≠ c)
    (split : ¬ (F ⊔ H).Reachable a d) :
    ∃ S, Whole F H S ∧ (K \ sew S H F).Reachable x y := by
  have l := next_in p g xa ai ay xi
  have r := next_in p.rev g yd cd.symm dx yc
  let S := fun v => (F.Adj a i ∧ (F ⊔ H).Reachable a v) ∨
    (F.Adj d c ∧ (F ⊔ H).Reachable d v)
  have w : Whole F H S := by
    intro u v e t
    exact t.imp (fun z => ⟨z.1,z.2.trans e⟩) (fun z => ⟨z.1,z.2.trans e⟩)
  have sa : S a ↔ F.Adj a i :=
    ⟨fun t => (t.resolve_right fun z => split z.2.symm).1,fun e => .inl ⟨e,.refl _⟩⟩
  have sd : S d ↔ F.Adj d c :=
    ⟨fun t => (t.resolve_left fun z => split z.2).1,fun e => .inr ⟨e,.refl _⟩⟩
  have m : (K \ sew S H F).Adj i c := by
    refine ⟨ic,fun e => split ((l.reachable.trans ?_).trans r.symm.reachable)⟩
    exact Adj.reachable (e.elim (fun h => Or.inr h.2) (fun h => Or.inl h.2))
  have q := exchange p w
  have leftPath := (q.off_arm xa ay).reachable.trans (spare p xa ai ay sa w).reachable
  have rightPath := (q.rev.off_arm yd dx).reachable.trans (spare p.rev yd cd.symm dx sd w).reachable
  exact ⟨_,w,(leftPath.trans m.reachable).trans rightPath.symm⟩

end
end FourColor.Augment.Local.Port.Dual.Moment.Phase.Region.Cut
