import MettapediaFourColor.LocalSixPivot

/-!
# A change of roles at seven ports

On x-a-b-c-d-e-y one of bc and cd must be outside F. Orient the arc
so it is bc. If F cannot move the mark anywhere along the arc, b and c
lie on a component away from the marked ends. Clear bc in the partner.
Only the two adjacent edges cd and de can now interrupt the route in
the new complement. The mark can move with this new partner held fixed.
-/

namespace FourColor.Augment.Local.Partner
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
variable {V : Type} [Fintype V] {G F H K : SimpleGraph V} [DecidableRel G.Adj]
  {x y a b c d e i j : V}

theorem between (p : Partner G F H x y) (g : Geometry G) (nt : ¬(G \ F).Reachable x y)
    (l : (G \ F).Reachable x a) (r : (G \ F).Reachable y b) (ab : G.Adj a b) :
    Site G F a b := by
  have f : F.Adj a b := Classical.byContradiction fun n => nt
    ((l.trans (show (G \ F).Adj a b from ⟨ab,n⟩).reachable).trans r.symm)
  exact p.move g nt f l r

theorem two_steps (p : Partner G F H x y) (g : Geometry G) (nt : ¬(G \ F).Reachable x y)
    (l : (G \ F).Reachable x a) (r : (G \ F).Reachable y c)
    (ab : G.Adj a b) (bc : G.Adj b c) (ac : a ≠ c) :
    Site G F a b ∨ Site G F b c := by
  by_cases t : F.Adj a b
  · have u : (G \ F).Adj b c := ⟨bc,fun f => ac (p.first.unique t.symm f)⟩
    exact .inl (p.between g nt l (r.trans u.symm.reachable) ab)
  exact .inr (p.between g nt (l.trans (show (G \ F).Adj a b from ⟨ab,t⟩).reachable) r bc)

def onArc (G F : SimpleGraph V) (a b c d e : V) :=
  Site G F a b ∨ Site G F b c ∨ Site G F c d ∨ Site G F d e

omit [Fintype V] [DecidableRel G.Adj] in
theorem onArc.rev (s : onArc G F a b c d e) : onArc G F e d c b a := by
  rcases s with ⟨K,t⟩|⟨K,t⟩|⟨K,t⟩|⟨K,t⟩
  · exact .inr (.inr (.inr ⟨K,t.rev⟩))
  · exact .inr (.inr (.inl ⟨K,t.rev⟩))
  · exact .inr (.inl ⟨K,t.rev⟩)
  exact .inl ⟨K,t.rev⟩

private theorem turn_right (p : Partner G F H x y) (g : Geometry G)
    (no : ¬Escape G x y F 1) (xa : G.Adj x a) (ab : G.Adj a b)
    (bc : (G \ F).Adj b c) (cd : G.Adj c d) (de : G.Adj d e) (ye : G.Adj y e)
    (ay : a ≠ y) (ex : e ≠ x) (ce : c ≠ e)
    (stop : ¬onArc G F a b c d e) :
    ∃ K, Partner G F K x y ∧ onArc G K a b c d e := by
  have nt : ¬(G \ F).Reachable x y := fun h => no (.here h)
  have l := (p.off_arm xa ay).reachable
  have r := (p.rev.off_arm ye ex).reachable
  have far : ¬(G \ F).Reachable x b := by
    intro w
    exact stop (.inr (.inr (p.two_steps g nt (w.trans bc.reachable) r cd de ce)))
  have back : ¬(G \ F).Reachable y b := fun w => stop (.inl (p.between g nt l w ab))
  have f : F.Adj a b := Classical.byContradiction fun n =>
    far (l.trans (show (G \ F).Adj a b from ⟨ab,n⟩).reachable)
  obtain ⟨K,q,t⟩ := p.spare g bc far back
  have u := ((q.symm.off_arm xa ay).reachable.trans
    (q.off_other f xa.ne.symm ay).reachable).trans t.reachable
  have v := (q.rev.symm.off_arm ye ex).reachable
  exact ⟨K,q,.inr (.inr (q.symm.two_steps g (fun h => no (.step q (.here h))) u v cd de ce))⟩

/-- Either keep the first matching and move the mark, or change the
partner at the old mark and move the mark keeping that partner. -/
theorem seven_pivot (p : Partner G F H x y) (g : Geometry G) (no : ¬Escape G x y F 1)
    (xa : G.Adj x a) (ab : G.Adj a b) (bc : G.Adj b c)
    (cd : G.Adj c d) (de : G.Adj d e) (ye : G.Adj y e)
    (ay : a ≠ y) (ex : e ≠ x) (ac : a ≠ c) (bd : b ≠ d) (ce : c ≠ e) :
    onArc G F a b c d e ∨ ∃ K, Partner G F K x y ∧ onArc G K a b c d e := by
  by_cases stop : onArc G F a b c d e
  · exact .inl stop
  right
  by_cases f : F.Adj b c
  · have t : (G \ F).Adj d c := ⟨cd.symm,fun h => bd (p.first.unique f.symm h.symm)⟩
    obtain ⟨K,q,s⟩ := p.rev.turn_right g (fun h => no h.rev) ye de.symm t bc.symm ab.symm xa ex ay
      ac.symm (fun u => stop u.rev)
    exact ⟨K,q.rev,s.rev⟩
  exact p.turn_right g no xa ab ⟨bc,f⟩ cd de ye ay ex ce stop

end
end FourColor.Augment.Local.Partner
