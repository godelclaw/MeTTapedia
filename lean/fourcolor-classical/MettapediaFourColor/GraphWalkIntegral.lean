import MettapediaFourColor.CycleFaceStokes

/-!
# Zero simple-cycle periods give zero closed-walk periods

The proof removes proper closed subwalks by strict length induction.
The only path-tail exception is an immediate edge and its reversal.
-/
namespace FourColor.GraphWalkIntegral

open SimpleGraph CycleFaceStokes

noncomputable section
attribute [local instance] Classical.propDecidable

variable {V A : Type*} [AddCommGroup A]
  {G : SimpleGraph V} (w : G.Dart → A)

theorem append {u v x : V} (p : G.Walk u v) (q : G.Walk v x) :
    integral w (p.append q) = integral w p + integral w q := by
  simp only [integral,Walk.darts_append,List.map_append,List.sum_append]

theorem cons {u v x : V} (edge : G.Adj u v) (p : G.Walk v x) :
    integral w (p.cons edge) = w ⟨(u,v),edge⟩ + integral w p := by
  simp only [integral,Walk.darts_cons,List.map_cons,List.sum_cons]

theorem return_edge (reverse : ∀ d, w d.symm = -w d)
    {u v : V} (edge : G.Adj u v) (p : G.Walk v u) (path : p.IsPath)
    (member : s(u, v) ∈ p.edges) : integral w (p.cons edge) = 0 := by
  classical
  cases p with
  | nil => exact False.elim (edge.ne rfl)
  | @cons v x u next rest =>
    have path_parts := (Walk.cons_isPath_iff next rest).mp path
    simp only [Walk.edges_cons,List.mem_cons] at member
    rcases member with same | later
    · have endpoint : x = u := by
        rcases Sym2.eq_iff.mp same with straight | crossed
        · exact False.elim (edge.ne straight.1)
        · exact crossed.1.symm
      subst x
      have rest_nil := (Walk.isPath_iff_nil.mp path_parts.1).eq_nil
      subst rest
      rw [cons,cons]
      have opposite : w ⟨(v,u),next⟩ = -w ⟨(u,v),edge⟩ := reverse ⟨(u,v),edge⟩
      simp only [integral,Walk.darts_nil,List.map_nil,List.sum_nil,opposite,add_zero,
        add_neg_cancel]
    · exact False.elim (path_parts.2
        (rest.mem_support_of_mem_edges later (by simp)))

theorem closed_of_simple (reverse : ∀ d, w d.symm = -w d) (inside : V → Prop)
    (simple : ∀ (v : V) (p : G.Walk v v), p.IsCycle →
      (∀ u, u ∈ p.support → inside u) → integral w p = 0)
    (v : V) (p : G.Walk v v) (supported : ∀ u, u ∈ p.support → inside u) :
    integral w p = 0 := by
  classical
  have main : ∀ n : ℕ, ∀ (v : V) (p : G.Walk v v), p.length = n →
      (∀ u, u ∈ p.support → inside u) → integral w p = 0 := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro v p count supported
      cases p with
      | nil => simp only [integral,Walk.darts_nil,List.map_nil,List.sum_nil]
      | @cons v x v edge tail =>
        by_cases path : tail.IsPath
        · by_cases back : s(v, x) ∈ tail.edges
          · exact return_edge w reverse edge tail path back
          · exact simple v (tail.cons edge)
              ((Walk.cons_isCycle_iff tail edge).mpr ⟨path,back⟩) supported
        · have failed : ¬∀ (z : V) (q : G.Walk z z), q.IsSubwalk tail → q.Nil := by
            intro all
            exact path (Walk.isPath_iff_isSubwalk_imp_nil.mpr all)
          push Not at failed
          obtain ⟨z,q,subwalk,nonempty⟩ := failed
          obtain ⟨before,after,rfl⟩ := subwalk
          have positive : 0 < q.length := Walk.not_nil_iff_lt_length.mp nonempty
          have small_q : q.length < n := by
            simp only [Walk.length_cons,Walk.length_append] at count
            omega
          have supported_q : ∀ u, u ∈ q.support → inside u := by
            intro u member
            apply supported u
            simp only [Walk.support_cons,List.mem_cons,Walk.mem_support_append_iff]
            tauto
          have zero_q := ih q.length small_q z q rfl supported_q
          let removed := (before.append after).cons edge
          have small_removed : removed.length < n := by
            simp only [removed,Walk.length_cons,Walk.length_append] at count ⊢
            omega
          have supported_removed : ∀ u, u ∈ removed.support → inside u := by
            intro u member
            apply supported u
            simp only [removed,Walk.support_cons,List.mem_cons,
              Walk.mem_support_append_iff] at member ⊢
            tauto
          have zero_removed := ih removed.length small_removed v removed rfl supported_removed
          simp only [removed,cons,append] at zero_removed ⊢
          simpa only [zero_q,add_zero] using zero_removed
  exact main p.length v p rfl supported

end
end FourColor.GraphWalkIntegral
