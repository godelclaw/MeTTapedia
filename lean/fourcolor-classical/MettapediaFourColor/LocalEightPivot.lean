import MettapediaFourColor.LocalSevenPivot

/-!
# At most two changes of partner on an octagon

Write the other arc from x to y as x-a-b-c-d-e-f-y. Focus on the edge cd.
If F uses it, a blocked mark leaves a free complementary component on
one side of cd. Changing that component frees the arc up to the last
two edges. If F misses cd and the mark is blocked, cd itself is on a
free component. Choose a partner containing cd and exchange roles.
-/
namespace FourColor.Augment.Local.Partner
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
variable {V : Type} {G F H K : SimpleGraph V} {x y a b c d e f : V}

def along (G F : SimpleGraph V) (a b c d e f : V) :=
  Site G F a b ∨ Site G F b c ∨ Site G F c d ∨ Site G F d e ∨ Site G F e f

theorem along.rev (h : along G F a b c d e f) : along G F f e d c b a := by
  rcases h with ⟨K,t⟩|⟨K,t⟩|⟨K,t⟩|⟨K,t⟩|⟨K,t⟩
  · exact .inr (.inr (.inr (.inr ⟨K,t.rev⟩)))
  · exact .inr (.inr (.inr (.inl ⟨K,t.rev⟩)))
  · exact .inr (.inr (.inl ⟨K,t.rev⟩))
  · exact .inr (.inl ⟨K,t.rev⟩)
  exact .inl ⟨K,t.rev⟩

variable [Fintype V] [DecidableRel G.Adj]

private theorem left_clear (p : Partner G F H x y) (g : Geometry G)
    (noExit : ¬Escape G x y F 1) (xa : G.Adj x a) (ab : G.Adj a b)
    (bc : G.Adj b c) (cd : F.Adj c d) (de : G.Adj d e) (ef : G.Adj e f)
    (yf : G.Adj y f) (ay : a ≠ y) (fx : f ≠ x) (bd : b ≠ d) (df : d ≠ f)
    (stop : ¬along G F a b c d e f) (far : ¬(G \ F).Reachable x c) :
    ∃ K, Partner G F K x y ∧ along G K a b c d e f := by
  have l := (p.off_arm xa ay).reachable
  have u : (G \ F).Adj b c := ⟨bc,fun h => bd (p.first.unique h.symm cd)⟩
  have no : ¬(G \ F).Reachable x b := fun t => far (t.trans u.reachable)
  have no' : ¬(G \ F).Reachable y b :=
    fun t => stop (.inl (p.between g (fun h => noExit (.here h)) l t ab))
  have bnd : F.Adj a b := Classical.byContradiction fun n => no
    (l.trans (show (G \ F).Adj a b from ⟨ab,n⟩).reachable)
  obtain ⟨K,q,w⟩ := p.spare g u no no'
  have r := ((q.symm.off_arm xa ay).reachable.trans
    (q.off_other bnd xa.ne.symm ay).reachable).trans w.reachable
  have cx : c ≠ x := fun t => far (t.symm ▸ Reachable.refl (G := G \ F) x)
  have cy : c ≠ y := by
    intro t
    subst c
    exact no' u.symm.reachable
  have s := r.trans (q.off_other cd cx cy).reachable
  have v := (q.rev.symm.off_arm yf fx).reachable
  exact ⟨K,q,.inr (.inr (.inr
    (q.symm.two_steps g (fun h => noExit (.step q (.here h))) s v de ef df)))⟩

private theorem middle_taken (p : Partner G F H x y) (g : Geometry G)
    (noExit : ¬Escape G x y F 1) (xa : G.Adj x a) (ab : G.Adj a b)
    (bc : G.Adj b c) (cd : F.Adj c d) (de : G.Adj d e) (ef : G.Adj e f)
    (yf : G.Adj y f) (ay : a ≠ y) (fx : f ≠ x) (ac : a ≠ c) (bd : b ≠ d)
    (ce : c ≠ e) (df : d ≠ f) (stop : ¬along G F a b c d e f) :
    ∃ K, Partner G F K x y ∧ along G K a b c d e f := by
  by_cases l : (G \ F).Reachable x c
  · have far : ¬(G \ F).Reachable y d :=
      fun r => stop (.inr (.inr (.inl
        (p.between g (fun h => noExit (.here h)) l r (p.first.sub cd)))))
    obtain ⟨K,q,t⟩ := p.rev.left_clear g (fun h => noExit h.rev) yf ef.symm de.symm
      cd.symm bc.symm ab.symm xa fx ay ce.symm ac.symm (fun u => stop u.rev) far
    exact ⟨K,q.rev,t.rev⟩
  exact p.left_clear g noExit xa ab bc cd de ef yf ay fx bd df stop l

/-- All partner changes before the final pivot retain the original
undirected mark. Each consecutive pair shares a complete matching. -/
theorem eight_pivot (p : Partner G F H x y) (g : Geometry G) (noExit : ¬Escape G x y F 2)
    (xa : G.Adj x a) (ab : G.Adj a b) (bc : G.Adj b c)
    (cd : G.Adj c d) (de : G.Adj d e) (ef : G.Adj e f) (yf : G.Adj y f)
    (ay : a ≠ y) (fx : f ≠ x) (ac : a ≠ c) (bd : b ≠ d) (ce : c ≠ e) (df : d ≠ f) :
    along G F a b c d e f ∨
      ∃ K, Partner G F K x y ∧ (along G K a b c d e f ∨
        ∃ L, Partner G K L x y ∧ along G L a b c d e f) := by
  by_cases stop : along G F a b c d e f
  · exact .inl stop
  right
  by_cases t : F.Adj c d
  · obtain ⟨K,q,h⟩ := p.middle_taken g (fun h => noExit h.weaken)
      xa ab bc t de ef yf ay fx ac bd ce df stop
    exact ⟨K,q,.inl h⟩
  have off : (G \ F).Adj c d := ⟨cd,t⟩
  have l : ¬(G \ F).Reachable x c := by
    intro h
    exact stop (.inr (.inr (.inr (p.two_steps g (fun z => noExit (.here z)) (h.trans off.reachable)
      (p.rev.off_arm yf fx).reachable de ef df))))
  have r : ¬(G \ F).Reachable y c := by
    intro h
    rcases p.two_steps g (fun z => noExit (.here z)) (p.off_arm xa ay).reachable h ab bc ac with u|u
    · exact stop (.inl u)
    exact stop (.inr (.inl u))
  obtain ⟨K,q,k⟩ := p.take_edge g off l r
  exact ⟨K,q,or_iff_not_imp_left.mpr
    (q.symm.middle_taken g (fun z => noExit (.step q z)) xa ab bc k de ef yf ay fx ac bd ce df)⟩

end
end FourColor.Augment.Local.Partner
