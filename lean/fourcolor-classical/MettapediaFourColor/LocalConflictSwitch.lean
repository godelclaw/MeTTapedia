import MettapediaFourColor.LocalCapJoint

/-!
# Moving the mark after a change of matching

Suppose the new complement has just two cycles. An old marked cycle
touches the opposite new cycle exactly when it contains a new legal
mark. The mark lies on the old cycle, where the original phase choice
was forced. Keeping just the new component partition preserves these
options. Whether the resulting partner finishes is a separate question.
-/
namespace FourColor.Augment.Local
open SimpleGraph Mettapedia.GraphTheory.FourColor Belt Partner
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
variable {V : Type} {G F H K J : SimpleGraph V} {x y z i j : V}

variable [Fintype V] [DecidableRel G.Adj]

/-- At a fixed mark the partner is determined by one mate per spare component. -/
theorem Partner.equal_of_seeds (p : Partner G F H x y) (q : Partner G F K x y)
    (g : Geometry G)
    (seeds : ∀ u, ¬either G F x y u →
      ∃ v w, (G \ F).Reachable u v ∧ H.Adj v w ∧ K.Adj v w) : H = K := by
  have keep : H ≤ K := by
    intro u v e
    by_contra off
    have a := p.compatible_of_avoid g q (le_refl (G \ K))
    have h : (G \ K).Adj u v := ⟨p.second.sub e,off⟩
    have free : ¬either G F x y u := by
      rintro (t|t)
      · exact a.1 ⟨u,v,h,e,t.symm⟩
      exact a.2.1 ⟨u,v,h,e,t.symm⟩
    obtain ⟨b,c,t,k,l⟩ := seeds u free
    obtain ⟨d,f⟩ := p.first.hit b
    have ne : c ≠ d := by
      rintro rfl
      rcases Sym2.eq_iff.mp ((p.shared _ _).mp ⟨f,k⟩) with ⟨rfl,_⟩|⟨rfl,_⟩
      · exact free (.inl t.symm)
      exact free (.inr t.symm)
    obtain ⟨r,rc,rd,all⟩ := last_neighbor g (p.second.sub k) (p.first.sub f) ne
    have s : (G \ K).Adj b r :=
      ⟨(all r).mpr (.inr (.inl rfl)),fun w => rc (q.second.unique w l)⟩
    exact rc (p.second.unique (a.2.2 _ _ s ⟨u,v,h,e,t⟩
      (fun w => rd (p.first.unique w f))) k)
  apply le_antisymm keep
  intro u v e
  obtain ⟨w,h⟩ := p.second.hit u
  rw [q.second.unique e (keep h)]
  exact h

theorem Partner.one_spare (p : Partner G F H x y) (q : Partner G F K x y)
    (g : Geometry G) (all : ∀ u, either G F x y u ∨ (G \ F).Reachable z u)
    (zx : z ≠ x) (zy : z ≠ y) (a : H.Adj z i) (b : K.Adj z j) (ne : i ≠ j)
    (r : Partner G F J x y) : J = H ∨ J = K := by
  obtain ⟨f,s⟩ := p.first.hit z
  obtain ⟨w,t⟩ := r.second.hit z
  have l := p.symm.off_other a zx zy
  have h := q.symm.off_other b zx zy
  have u := r.symm.off_other t zx zy
  have choices := list_three g l.1 h.1 (p.first.sub s) ne
    (by rintro rfl; exact l.2 s) (by rintro rfl; exact h.2 s)
  rcases choices w u.1 with rfl|rfl|rfl
  · exact .inl (r.equal_of_seeds p g fun v no =>
      ⟨_,_,((all v).resolve_left no).symm,t,a⟩)
  · exact .inr (r.equal_of_seeds q g fun v no =>
      ⟨_,_,((all v).resolve_left no).symm,t,b⟩)
  exact (u.2 s).elim

/-- A new site on the old component of x. The endpoints are ordered
by the new sides, so the step comes with the whole next partner. -/
def ReturnSite (G F H : SimpleGraph V) (x y i j : V) :=
  (G \ F).Reachable x i ∧ (G \ F).Adj i j ∧
  (G \ H).Reachable x i ∧ (G \ H).Reachable y j ∧ Site G H i j

omit [Fintype V] [DecidableRel G.Adj] in
private theorem boundary {v : V} (path : (G \ F).Reachable x v)
    (out : ¬(G \ H).Reachable x v) :
    ∃ i j, (G \ F).Reachable x i ∧ (G \ F).Adj i j ∧
      (G \ H).Reachable x i ∧ ¬(G \ H).Reachable x j := by
  obtain ⟨w⟩ := path
  induction w using SimpleGraph.Walk.concatRec with
  | Hnil => exact (out (.refl _)).elim
  | @Hconcat root a b t e ih =>
    by_cases inside : (G \ H).Reachable root a
    · exact ⟨_,_,⟨t⟩,e,inside,out⟩
    exact ih inside

theorem Cap.touch_iff_return (p : Partner G F H x y) (g : Geometry G)
    (t : TwoCycles G H x y) :
    Cap.Touch G F H x y ↔ ∃ i j, ReturnSite G F H x y i j := by
  constructor
  · rintro ⟨v,h,k⟩
    obtain ⟨a,b,c,e,l,n⟩ := boundary (H := H) h (fun u => t.1 (u.trans k.symm))
    have m : H.Adj a b := by
      by_contra no
      exact n (l.trans (show (G \ H).Adj a b from ⟨e.1,no⟩).reachable)
    have r := (t.2 b).resolve_left n
    exact ⟨a,b,c,e,l,r,(p.symm.sites g t.1).mpr ⟨m,.inl ⟨l,r⟩⟩⟩
  rintro ⟨a,b,c,e,_,r,_⟩
  exact ⟨b,c.trans e.reachable,r⟩

/-- Flipping a spare cycle cannot remove a return site if the two
new sides stay the same. -/
theorem ReturnSite.transfer (s : ReturnSite G F H x y i j) (g : Geometry G)
    (p : Partner G F H x y) (q : Partner G F K x y)
    (t : TwoCycles G K x y)
    (same : ∀ u, (G \ H).Reachable x u ↔ (G \ K).Reachable x u)
    (apart : ¬(G \ H).Reachable x y) : ReturnSite G F K x y i j := by
  obtain ⟨a,b,l,r,_,w⟩ := s
  have m : K.Adj i j := by
    by_contra off
    have e : (G \ K).Adj i j := ⟨b.1,off⟩
    exact (p.compatible_of_avoid g q (le_refl (G \ K))).1 ⟨i,j,e,w.mark.1,a.symm⟩
  have u := (same i).mp l
  have v := (t.2 j).resolve_left (fun h => apart (((same j).mpr h).trans r.symm))
  exact ⟨a,b,u,v,(q.symm.sites g t.1).mpr ⟨m,.inl ⟨u,v⟩⟩⟩

/-- Permit both directions of the old edge and any new mark internal to U. -/
def Confined (G : SimpleGraph V) (x y : V) (U : V → Prop) (F H : SimpleGraph V) :=
  ∃ i j, Partner G F H i j ∧ (s(i,j) = s(x,y) ∨ (U i ∧ U j))

omit [Fintype V] [DecidableRel G.Adj] in
theorem Confined.fixed [Finite V] {U : V → Prop} (p : Partner G F H x y)
    (apart : ¬(G \ F).Reachable x y) (miss : ∀ v, U v → ¬(G \ F).Reachable x v)
    (step : Confined G x y U F K) : Partner G F K x y := by
  obtain ⟨i,j,q,eq|⟨a,b⟩⟩ := step
  · rcases Sym2.eq_iff.mp eq with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact q
    exact q.rev
  rcases (p.link apart q).2 with ⟨l,_⟩|⟨l,_⟩
  · exact (miss _ a l).elim
  exact (miss _ b l).elim

end
end FourColor.Augment.Local
