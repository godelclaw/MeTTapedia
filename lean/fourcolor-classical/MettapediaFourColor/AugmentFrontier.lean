import MettapediaFourColor.AugmentPaired
import MettapediaFourColor.AugmentClassify
import MettapediaFourColor.AugmentShortage

/-! # Reconstruction from a choice of improved signs -/

namespace FourColor.Augment
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section

variable {V : Type} [Fintype V] {G M : SimpleGraph V} {q : V → F2}

variable [DecidableRel G.Adj]

/-- At the phase interface use the same case split with the joint crossing law. -/
theorem classify (g : Geometry G) (s : State G M q) (e : ∃ c, Free M c) :
    Frontier G M q ∨ ∃ N r, State G N r ∧ rank N < rank M := by
  apply classify_with g s e
  intro I _ _ cut
  obtain ⟨N,r,t,_,lt,_⟩ := cut.advance s
  exact ⟨N,r,t,lt⟩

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
          obtain ⟨N,r,t,_,lt⟩ := (supply_iff (fun i => (degree_instance_independent i _ _).trans (g.incidentDegree i)) s pos).mp
            (chooseSigns M q o (o.bound g))
          exact ⟨N,r,t,lt⟩
        exact success
      obtain ⟨N,r,t,lt⟩ := step
      exact ih (rank N) (lt.trans_eq eq) t rfl
    exact terminal triples s (not_exists.mp e)

theorem from_cut (g : Geometry G) (h : Selection G) : TaitColorable G := by
  obtain ⟨_,s,_⟩ := start G fun v => ((degree_instance_independent v _ _).trans (g.incidentDegree v)).le
  exact finish g h s

end
end FourColor.Augment
