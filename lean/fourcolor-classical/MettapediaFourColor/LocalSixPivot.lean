import MettapediaFourColor.LocalPhaseChoice

/-!
# Escape or two different pivots on a six-cycle

Mark xy. On the other arc x-a-b-c-d-y only ab, bc, cd can belong to
either perfect matching. With just one of these edges in the first
matching, it joins the two marked components. With both ab and cd,
the middle edge bc is the only possible obstruction to the detour
in the second complement. If it lies on a third component we can
change that entire component to clear the route.
-/

namespace FourColor.Augment.Local.Partner
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
variable {V : Type} [Fintype V] {G F H K : SimpleGraph V} [DecidableRel G.Adj]
  {x y a b c d i j : V}

omit [Fintype V] [DecidableRel G.Adj] in
theorem off_arm (p : Partner G F H x y) (e : G.Adj x a) (n : a ≠ y) :
    (G \ F).Adj x a := ⟨e,fun f => n (p.first.unique f p.mark.1)⟩

omit [Fintype V] [DecidableRel G.Adj] in
theorem off_other (p : Partner G F H x y) (f : F.Adj a b)
    (l : a ≠ x) (r : a ≠ y) : (G \ H).Adj a b := by
  refine ⟨p.first.sub f,fun h => ?_⟩
  exact (Sym2.eq_iff.mp ((p.shared _ _).mp ⟨f,h⟩)).elim (fun w => l w.1) (fun w => r w.1)

/-- This is a geometric sufficient condition for finishing, independent
of noncolourability and of the choice of partner on the free cycles. -/
theorem six_escape (p : Partner G F H x y) (g : Geometry G)
    (xa : G.Adj x a) (ab : F.Adj a b) (bc : (G \ F).Adj b c)
    (cd : F.Adj c d) (yd : G.Adj y d) (ay : a ≠ y) (dx : d ≠ x)
    (l : ¬(G \ F).Reachable x b) (r : ¬(G \ F).Reachable y b) :
    Escape G x y F 1 := by
  obtain ⟨_,q,e⟩ := p.spare g bc l r
  have t := (q.symm.off_arm xa ay).reachable.trans
    (q.off_other ab xa.ne.symm ay).reachable
  have u := (q.rev.symm.off_arm yd dx).reachable.trans
    (q.off_other cd.symm dx yd.ne.symm).reachable
  exact .step q (.here ((t.trans e.reachable).trans u.symm))

def middle (a b c d i j : V) :=
  (i = a ∧ j = b) ∨ (i = b ∧ j = c) ∨ (i = c ∧ j = d)

theorem six_link (p : Partner G F H x y) (g : Geometry G) (no : ¬Escape G x y F 1)
    (xa : G.Adj x a) (ab : G.Adj a b) (bc : G.Adj b c)
    (cd : G.Adj c d) (yd : G.Adj y d) (ay : a ≠ y) (dx : d ≠ x)
    (ac : a ≠ c) (bd : b ≠ d) :
    ∃ i j, middle a b c d i j ∧ Link G F x y i j := by
  have l := (p.off_arm xa ay).reachable
  have r := (p.rev.off_arm yd dx).reachable
  by_cases mid : F.Adj b c
  · have u : (G \ F).Adj a b := ⟨ab,fun h => ac (p.first.unique h.symm mid)⟩
    have v : (G \ F).Adj d c := ⟨cd.symm,fun h => bd (p.first.unique mid.symm h.symm)⟩
    exact ⟨b,c,.inr (.inl ⟨rfl,rfl⟩),mid,.inl ⟨l.trans u.reachable,r.trans v.reachable⟩⟩
  have e : (G \ F).Adj b c := ⟨bc,mid⟩
  by_cases nb : (G \ F).Reachable y b
  · have f : F.Adj a b := Classical.byContradiction fun n => no
      (.here ((l.trans (show (G \ F).Adj a b from ⟨ab,n⟩).reachable).trans nb.symm))
    exact ⟨a,b,.inl ⟨rfl,rfl⟩,f,.inl ⟨l,nb⟩⟩
  have v : F.Adj c d := Classical.byContradiction fun n => nb
    ((r.trans (show (G \ F).Adj c d from ⟨cd,n⟩).symm.reachable).trans e.symm.reachable)
  by_cases u : (G \ F).Reachable x b
  · exact ⟨c,d,.inr (.inr ⟨rfl,rfl⟩),v,.inl ⟨u.trans e.reachable,r⟩⟩
  have f : F.Adj a b := Classical.byContradiction fun n =>
    u (l.trans (show (G \ F).Adj a b from ⟨ab,n⟩).reachable)
  exact (no (p.six_escape g xa f e v yd ay dx u nb)).elim

omit [Fintype V] [DecidableRel G.Adj] in
theorem middle_ne (h : middle a b c d i j) (xa : G.Adj x a) (yd : G.Adj y d)
    (ay : a ≠ y) (dx : d ≠ x) (bx : b ≠ x) (by' : b ≠ y) :
    s(i,j) ≠ s(x,y) := by
  intro t
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
    rcases Sym2.eq_iff.mp t with ⟨u,v⟩|⟨u,v⟩
  · exact xa.ne u.symm
  · exact ay u
  · exact bx u
  · exact by' u
  · exact yd.ne v.symm
  exact dx v

/-- Each matching can be retained while moving the mark. The two
destinations are different undirected edges. -/
theorem six_pivots (p : Partner G F H x y) (g : Geometry G)
    (no : ¬Escape G x y F 1) (no' : ¬Escape G x y H 1)
    (xa : G.Adj x a) (ab : G.Adj a b) (bc : G.Adj b c)
    (cd : G.Adj c d) (yd : G.Adj y d) (ay : a ≠ y) (dx : d ≠ x)
    (ac : a ≠ c) (bd : b ≠ d) (bx : b ≠ x) :
    ∃ i j u v, middle a b c d i j ∧ middle a b c d u v ∧
      Site G F i j ∧ Site G H u v ∧ s(i,j) ≠ s(u,v) := by
  obtain ⟨i,j,m,w⟩ := p.six_link g no xa ab bc cd yd ay dx ac bd
  obtain ⟨u,v,n,z⟩ := p.symm.six_link g no' xa ab bc cd yd ay dx ac bd
  refine ⟨i,j,u,v,m,n,(p.sites g (fun z => no (.here z))).mpr w,
    (p.symm.sites g (fun z => no' (.here z))).mpr z,?_⟩
  intro t
  have by' : b ≠ y := by rintro rfl; exact g.triangle xa ab p.edge.symm
  apply middle_ne m xa yd ay dx bx by'
  apply (p.shared i j).mp
  have hh := z.1
  rcases Sym2.eq_iff.mp t with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact ⟨w.1,hh⟩
  exact ⟨w.1,hh.symm⟩

end
end FourColor.Augment.Local.Partner
