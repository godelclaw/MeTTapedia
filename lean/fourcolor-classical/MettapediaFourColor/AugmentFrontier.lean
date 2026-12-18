import MettapediaFourColor.AugmentTait
import MettapediaFourColor.AugmentDensity
import MettapediaFourColor.AugmentShortage

/-! # The obstruction left by the star and the three-edge exchange -/

namespace FourColor.Augment
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section

variable {V : Type} [Fintype V] {G M : SimpleGraph V} {q : V → F2}

/-- At each free vertex there must be a matched pair nearby which
touches a second matched pair along an edge of the remainder. -/
structure Frontier (G M : SimpleGraph V) (q : V → F2) : Prop extends State G M q where
  openEnd : ∃ c, Free M c
  independent : ∀ ⦃c d⦄, Free M c → G.Adj c d → ¬Free M d
  equal : ∀ ⦃c x y d⦄, Free M c → G.Adj c x → M.Adj x y → G.Adj y d → Free M d → q x = q y
  crowded : ∀ c, Free M c → ¬Clear G M c
  unpaired : ∀ (I : Type) [Fintype I] [Nonempty I], IsEmpty (Crossing G M q I)

theorem Frontier.bound [DecidableRel G.Adj] (o : Frontier G M q) (g : Geometry G) :
    8 * rank M ≤ 3 * Fintype.card V := density g o.toState o.independent o.crowded

omit [Fintype V] in
theorem Frontier.long_edge (o : Frontier G M q) (c : V) (f : Free M c) :
    ∃ x y z w, G.Adj c x ∧ M.Adj x y ∧ M.Adj z w ∧
      ((G.Adj x z ∧ ¬M.Adj x z) ∨ (G.Adj y z ∧ ¬M.Adj y z)) := by
  have h := o.crowded c f
  unfold Clear Free at h
  push Not at h
  obtain ⟨x,y,e,m,h⟩ := h
  by_cases a : ∀ z, G.Adj x z → z ≠ y → Free M z
  · obtain ⟨z,k,d,w,t⟩ := h a
    exact ⟨x,y,z,w,e,m,t,.inr ⟨k,fun r => d (o.unique r m.symm)⟩⟩
  unfold Free at a
  push Not at a
  obtain ⟨z,k,d,w,t⟩ := a
  exact ⟨x,y,z,w,e,m,t,.inl ⟨k,fun r => d (o.unique r m)⟩⟩

variable [DecidableRel G.Adj]

/-- Every unfinished state supplies a strictly improving change or meets
the explicit local obstructions. The second alternative does not assert
that no improvement exists. -/
theorem classify (g : Geometry G) (s : State G M q) (e : ∃ c, Free M c) :
    Frontier G M q ∨ ∃ N r, State G N r ∧ rank N < rank M := by
  classical
  by_cases done : ∃ c d, Free M c ∧ G.Adj c d ∧ Free M d
  · obtain ⟨c,d,f,a,k⟩ := done
    obtain ⟨N,m,t⟩ := adjacent s f k a
    exact .inr ⟨N,q,t,descent m.keep m.gain⟩
  by_cases short : ∃ c x y d, Free M c ∧ G.Adj c x ∧ M.Adj x y ∧
      G.Adj y d ∧ Free M d ∧ q x ≠ q y
  · obtain ⟨c,x,y,d,f,a,b,h,k,w⟩ := short
    have ne : c ≠ d := fun eq => g.triangle a (s.sub b) (eq.symm ▸ h)
    exact .inr (three s f k a b h ne w)
  by_cases star : ∃ c, Free M c ∧ Clear G M c
  · obtain ⟨c,f,h⟩ := star
    exact .inr (supply g s c f h)
  by_cases cuts : ∀ (I : Type) [Fintype I] [Nonempty I], IsEmpty (Crossing G M q I)
  · exact .inl ⟨s,e,fun c d f a k => done ⟨c,d,f,a,k⟩,
      fun c x y d f a b h k => Classical.byContradiction fun w => short ⟨c,x,y,d,f,a,b,h,k,w⟩,
      fun c f h => star ⟨c,f,h⟩,cuts⟩
  push Not at cuts
  obtain ⟨I,fi,ne,h⟩ := cuts
  have : Nonempty (Crossing G M q I) := by simpa using h
  obtain ⟨cut⟩ := this
  obtain ⟨N,r,t,_,lt,_⟩ := cut.advance s
  exact .inr ⟨N,r,t,lt⟩

def Selection (G : SimpleGraph V) [DecidableRel G.Adj] :=
  ∀ M q, Frontier G M q → 8 * rank M ≤ 3 * Fintype.card V → Supply G (rank M)

/-- Induction keeps the full current matching and sign witness. -/
theorem finish (g : Geometry G) (chooseSigns : Selection G)
    (s : State G M q) : TaitColorable G := by
  classical
  have triples := g.triples
  generalize eq : rank M = n
  induction n using Nat.strong_induction_on generalizing M q with
  | h n ih =>
    by_cases e : ∃ c, Free M c
    · have step : ∃ N r, State G N r ∧ rank N < rank M := by
        rcases classify g s e with o | success
        · have pos : 0 < rank M := by
            obtain ⟨x,h⟩ := e
            exact Finset.card_pos.mpr ⟨x,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩⟩
          obtain ⟨N,r,t,_,lt⟩ := (supply_iff g.incidentDegree s pos).mp
            (chooseSigns M q o (o.bound g))
          exact ⟨N,r,t,lt⟩
        exact success
      obtain ⟨N,r,t,lt⟩ := step
      exact ih (rank N) (lt.trans_eq eq) t rfl
    exact terminal triples s (not_exists.mp e)

theorem from_cut (g : Geometry G) (h : Selection G) : TaitColorable G := by
  obtain ⟨_,s,_⟩ := start G fun v => (g.incidentDegree v).le
  exact finish g h s

end
end FourColor.Augment
