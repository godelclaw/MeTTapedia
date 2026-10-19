import MettapediaFourColor.P2Conditional
import FourColor.Bulk.Cfg.Grp08_00
import FourColor.Bulk.Cfg.Grp09_00
import FourColor.Bulk.Cfg.Grp11_00

/-! # Pentagonal neighbours of a degree-six face

Three retained configurations recognize degree-six collars directly from
the cyclic neighbour arities. Their recognition is reused from Gonthier's
construction quizzes, ported to Lean by Chris Emery. This concerns degree
conditions, not zero final charge under a discharging scheme.

The supply statement below does not assert that its pentagon pair differs
from a previously chosen pair, lies inside a marked region, has a disjoint
core, or decreases marked area when used for relocation. -/

namespace FourColor.ReferenceP2HexSupply

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 100000

def q3 : Quiz := ⟨.askR .qa6 (.ask1 .qa5),.askR .qa6 (.ask1 .qa5)⟩
def q6 : Quiz := ⟨.askR .qa6 .ask0,.askR .qa6 (.askLR .qa6 (.ask1 .qa5) (.ask1 .qa5))⟩
def q20 : Quiz := ⟨.askR .qa6 .ask0,
  .askR .qa6 (.askLR .qa6 (.askR .qa6 (.askR .qa6 (.ask1 .qa6))) (.ask1 .qa5))⟩

private theorem quiz_entry (i : Nat) (bound : i < theConfigs.length) :
    (theQuizzes.getD i (⟨.ask0,.ask0⟩,false)).1 = cfquiz (theConfigs.getD i default) := by
  have same := congrArg (fun l : List (Quiz × Bool) => l[i]?) theQuizzes_eq
  simp only [List.getElem?_map,List.getElem?_eq_getElem bound,Option.map_some] at same
  have left_bound : i < theQuizzes.length := by
    simpa only [← theQuizzes_eq,List.length_map] using bound
  rw [List.getElem?_eq_getElem left_bound] at same
  simpa only [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem bound,
    List.getElem?_eq_getElem left_bound,Option.getD_some] using
    (congrArg Prod.fst (Option.some.inj same)).symm

theorem quiz3_exact : cfquiz (theConfigs.getD 3 default) = q3 := by
  exact (quiz_entry 3 (by rw [length_theConfigs]; decide)).symm

theorem quiz6_exact : cfquiz (theConfigs.getD 6 default) = q6 := by
  exact (quiz_entry 6 (by rw [length_theConfigs]; decide)).symm

theorem quiz20_exact : cfquiz (theConfigs.getD 20 default) = q20 := by
  exact (quiz_entry 20 (by rw [length_theConfigs]; decide)).symm

variable {D : Type} [Finite D] (G : Hypermap D)
  (plain : G.Plain) (cubic : G.Cubic)

def neighbour (x : D) (n : Nat) : D := G.edge (G.face^[n] x)
def degree (x : D) (n : Nat) : Nat := G.arity (neighbour G x n)

omit [Finite D] in
private theorem periodic (x : D) (six : G.arity x = 6) : G.face^[6] x = x := by
  simpa only [six] using G.iterate_face_arity x

include plain in
omit [Finite D] in
private theorem node_prev (x : D) (six : G.arity x = 6) :
    G.node x = neighbour G x 5 := by
  have h := plain.node_face (G.face^[5] x)
  have cycle : G.face (G.face^[5] x) = x := periodic G x six
  rw [cycle] at h
  exact h

include plain cubic in
private theorem right_arity (x : D) :
    G.arity (G.qstepR x) = degree G x 1 := by
  have h : G.qstepR x = G.face (G.edge (G.face x)) := by
    change G.node (G.edge x) = _
    rw [← plain.node_face x]
    exact cubic.node_node (G.face x)
  rw [h,G.arity_face]
  rfl

include plain in
omit [Finite D] in
private theorem left_back (x : D) (six : G.arity x = 6) :
    G.qstepL x = neighbour G x 4 := by
  have cycle : G.face (G.face (G.face^[4] x)) = x := periodic G x six
  conv_lhs => rw [← cycle]
  unfold Hypermap.qstepL
  rw [plain.node_face,plain.edge_edge,plain.node_face]
  rfl

include plain in
omit [Finite D] in
private theorem right_left_back (x : D) (six : G.arity x = 6) :
    G.qstepR (G.qstepL x) = neighbour G x 3 := by
  rw [left_back G plain x six]
  change G.node (G.edge (G.edge (G.face^[4] x))) = _
  rw [plain.edge_edge]
  exact plain.node_face (G.face^[3] x)

include plain in
omit [Finite D] in
private theorem right_right_left_back (x : D) (six : G.arity x = 6) :
    G.qstepR (G.qstepR (G.qstepL x)) = neighbour G x 2 := by
  rw [right_left_back G plain x six]
  change G.node (G.edge (G.edge (G.face^[3] x))) = _
  rw [plain.edge_edge]
  exact plain.node_face (G.face^[2] x)

include plain cubic in
omit [Finite D] in
private theorem root_right (x : D) :
    G.qstepR (G.edge (G.node (G.node x))) = x := by
  unfold Hypermap.qstepR
  rw [plain.edge_edge,cubic.node_node_node]

include cubic in
private theorem root_arity (x : D) :
    G.arity (G.node (G.node x)) = degree G x 0 := by
  rw [cubic.node_node,G.arity_face]
  rfl

include plain in
private theorem root_edge_arity (x : D) (six : G.arity x = 6) :
    G.arity (G.edge (G.node (G.node x))) = degree G x 5 := by
  have h := G.nodeK (G.node x)
  have same : G.arity (G.edge (G.node (G.node x))) = G.arity (G.node x) := by
    exact (G.arity_face _).symm.trans (congrArg G.arity h)
  rw [same,node_prev G plain x six]
  rfl

include plain cubic in
theorem fits3 (x : D) (six : G.arity x = 6)
    (a0 : degree G x 0 = 6) (a1 : degree G x 1 = 5) (a5 : degree G x 5 = 5) :
    G.Fitqz x q3 := by
  change [6,5,6,5] = [G.arity x,G.arity (G.qstepR x),G.arity (G.edge x),
    G.arity (G.qstepR (G.edge x))]
  have last : G.qstepR (G.edge x) = G.node x := by
    unfold Hypermap.qstepR
    rw [plain.edge_edge]
  rw [last,node_prev G plain x six,right_arity G plain cubic x,six,a1]
  change [6,5,6,5] = [6,5,degree G x 0,degree G x 5]
  rw [a0,a5]

include plain cubic in
theorem fits6 (x : D) (six : G.arity x = 6)
    (a0 : degree G x 0 = 6) (a5 : degree G x 5 = 6)
    (a1 : degree G x 1 = 5) (a4 : degree G x 4 = 5) :
    G.Fitqz (G.node (G.node x)) q6 := by
  change [6,6,6,5,5] = [G.arity (G.node (G.node x)),
    G.arity (G.edge (G.node (G.node x))),
    G.arity (G.qstepR (G.edge (G.node (G.node x)))),
    G.arity (G.qstepL (G.qstepR (G.edge (G.node (G.node x))))),
    G.arity (G.qstepR (G.qstepR (G.edge (G.node (G.node x)))))]
  rw [root_arity G cubic,root_edge_arity G plain x six,root_right G plain cubic,
    left_back G plain x six,right_arity G plain cubic,six]
  change [6,6,6,5,5] = [degree G x 0,degree G x 5,6,degree G x 4,degree G x 1]
  rw [a0,a5,a4,a1]

include plain cubic in
theorem fits20 (x : D) (six : G.arity x = 6)
    (a0 : degree G x 0 = 6) (a1 : degree G x 1 = 5)
    (a2 : degree G x 2 = 6) (a3 : degree G x 3 = 6)
    (a4 : degree G x 4 = 6) (a5 : degree G x 5 = 6) :
    G.Fitqz (G.node (G.node x)) q20 := by
  change [6,6,6,6,6,6,5] = [G.arity (G.node (G.node x)),
    G.arity (G.edge (G.node (G.node x))),
    G.arity (G.qstepR (G.edge (G.node (G.node x)))),
    G.arity (G.qstepL (G.qstepR (G.edge (G.node (G.node x))))),
    G.arity (G.qstepR (G.qstepL (G.qstepR (G.edge (G.node (G.node x)))))),
    G.arity (G.qstepR (G.qstepR (G.qstepL (G.qstepR (G.edge (G.node (G.node x))))))),
    G.arity (G.qstepR (G.qstepR (G.edge (G.node (G.node x)))))]
  rw [root_arity G cubic,root_edge_arity G plain x six,root_right G plain cubic,
    right_right_left_back G plain x six,right_left_back G plain x six,
    left_back G plain x six,right_arity G plain cubic,six]
  change [6,6,6,6,6,6,5] =
    [degree G x 0,degree G x 5,6,degree G x 4,degree G x 3,degree G x 2,degree G x 1]
  rw [a0,a5,a4,a3,a2,a1]

omit [Finite D] in
/-- Recentring keeps the actual dart observations, including the cyclic order. -/
theorem degree_shift (x : D) (j n : Nat) :
    degree G (G.face^[j] x) n = degree G x (n+j) := by
  unfold degree neighbour
  rw [Function.iterate_add_apply]

omit [Finite D] in
theorem degree_period (x : D) (six : G.arity x = 6) (n : Nat) :
    degree G x (n+6) = degree G x n := by
  unfold degree neighbour
  rw [Function.iterate_add_apply,periodic G x six]

include plain cubic in
/-- A pentagonal neighbour of a hexagon cannot be isolated in its six-place
collar when all neighbours have degree five or six and these three retained
quizzes are absent. No embedded occurrence or colouring choice is assumed. -/
theorem pentagon_has_partner (x : D) (six : G.arity x = 6)
    (small : ∀ n < 6, degree G x n = 5 ∨ degree G x n = 6)
    (pentagon : degree G x 1 = 5)
    (no3 : ∀ y, ¬ G.Fitqz y q3)
    (no6 : ∀ y, ¬ G.Fitqz y q6)
    (no20 : ∀ y, ¬ G.Fitqz y q20) :
    degree G x 0 = 5 ∨ degree G x 2 = 5 := by
  rcases small 0 (by decide) with a0 | a0
  · exact Or.inl a0
  rcases small 2 (by decide) with a2 | a2
  · exact Or.inr a2
  exfalso
  have a5 : degree G x 5 = 6 := by
    rcases small 5 (by decide) with a5 | a5
    · exact False.elim (no3 x (fits3 G plain cubic x six a0 pentagon a5))
    · exact a5
  have a4 : degree G x 4 = 6 := by
    rcases small 4 (by decide) with a4 | a4
    · exact False.elim (no6 _ (fits6 G plain cubic x six a0 a5 pentagon a4))
    · exact a4
  have a3 : degree G x 3 = 6 := by
    rcases small 3 (by decide) with a3 | a3
    · apply False.elim (no3 (G.face^[2] x) ?_)
      apply fits3 G plain cubic _ (by simpa only [G.arity_iterate_face] using six)
      · simpa only [degree_shift,Nat.reduceAdd] using a2
      · simpa only [degree_shift,Nat.reduceAdd] using a3
      · simpa only [degree_shift,Nat.reduceAdd,degree_period G x six 1] using pentagon
    · exact a3
  exact no20 _ (fits20 G plain cubic x six a0 pentagon a2 a3 a4 a5)

/-- Minimal-counterexample geometry and precisely the retained exclusions
supply the hypotheses of the collar law. -/
theorem minimal_partner (minimal : G.MinimalCounterExample) (x : D)
    (six : G.arity x = 6) (upper : ∀ n < 6, degree G x n ≤ 6)
    (pentagon : degree G x 1 = 5) :
    degree G x 0 = 5 ∨ degree G x 2 = 5 := by
  apply pentagon_has_partner G minimal.plain minimal.cubic x six
  · intro n hn
    have lower := minimal.pentagonal (neighbour G x n)
    have bound := upper n hn
    change 4 < degree G x n at lower
    omega
  · exact pentagon
  · intro y
    rw [← quiz3_exact]
    apply P2Conditional.no_fit_reducible_quiz ?_ ?_ minimal y
    · simpa only [List.getElem!_eq_getElem?_getD,← List.getD_eq_getElem?_getD] using
        Bulk.Cfg003.reducible 3 (by decide +kernel) (by decide +kernel)
    · rw [quiz3_exact]
      exact ⟨trivial,trivial⟩
  · intro y
    rw [← quiz6_exact]
    apply P2Conditional.no_fit_reducible_quiz ?_ ?_ minimal y
    · simpa only [List.getElem!_eq_getElem?_getD,← List.getD_eq_getElem?_getD] using
        Bulk.Cfg006.reducible 6 (by decide +kernel) (by decide +kernel)
    · rw [quiz6_exact]
      exact ⟨trivial,trivial⟩
  · intro y
    rw [← quiz20_exact]
    apply P2Conditional.no_fit_reducible_quiz ?_ ?_ minimal y
    · simpa only [List.getElem!_eq_getElem?_getD,← List.getD_eq_getElem?_getD] using
        Bulk.Cfg020.reducible 20 (by decide +kernel) (by decide +kernel)
    · rw [quiz20_exact]
      exact ⟨trivial,trivial⟩

private theorem right_edge_arity (x : D) :
    G.arity (G.edge (G.qstepR x)) = degree G x 0 := by
  have h := G.nodeK (G.edge x)
  change G.face (G.edge (G.qstepR x)) = G.edge x at h
  exact (G.arity_face _).symm.trans (congrArg G.arity h)

/-- The two consecutive pentagonal readings are the two sides of one
specified actual edge. This is the literal P2 interface used by the reference
smaller-map construction. -/
theorem minimal_actual_site (minimal : G.MinimalCounterExample) (x : D)
    (six : G.arity x = 6) (upper : ∀ n < 6, degree G x n ≤ 6)
    (pentagon : degree G x 1 = 5) :
    ∃ d, (d = G.qstepR x ∨ d = G.qstepR (G.face x)) ∧
      G.arity d = 5 ∧ G.arity (G.edge d) = 5 := by
  rcases minimal_partner G minimal x six upper pentagon with left | right
  · refine ⟨G.qstepR x,Or.inl rfl,?_,?_⟩
    · exact (right_arity G minimal.plain minimal.cubic x).trans pentagon
    · exact (right_edge_arity G x).trans left
  · refine ⟨G.qstepR (G.face x),Or.inr rfl,?_,?_⟩
    · simpa only [show G.face x = G.face^[1] x from rfl,
        right_arity G minimal.plain minimal.cubic,degree_shift,Nat.reduceAdd] using right
    · simpa only [show G.face x = G.face^[1] x from rfl,
        right_edge_arity G,degree_shift,Nat.reduceAdd] using pentagon

/-- If the bounded-degree collar hypothesis fails, retain its actual large
face rather than claiming another site was supplied. -/
theorem minimal_site_or_large (minimal : G.MinimalCounterExample) (x : D)
    (six : G.arity x = 6) (pentagon : degree G x 1 = 5) :
    (∃ n < 6, 7 ≤ degree G x n) ∨
      ∃ d, (d = G.qstepR x ∨ d = G.qstepR (G.face x)) ∧
        G.arity d = 5 ∧ G.arity (G.edge d) = 5 := by
  classical
  by_cases upper : ∀ n < 6, degree G x n ≤ 6
  · exact Or.inr (minimal_actual_site G minimal x six upper pentagon)
  · push Not at upper
    obtain ⟨n,hn,large⟩ := upper
    exact Or.inl ⟨n,hn,large⟩

/-- The supplied edge is adjacent to either endpoint of the specified
hexagon--pentagon edge. No preferred cyclic starting position is required. -/
theorem minimal_hexagon_pair (minimal : G.MinimalCounterExample) (x : D)
    (six : G.arity x = 6) (upper : ∀ n < 6, degree G x n ≤ 6)
    (pentagon : G.arity (G.edge x) = 5) :
    ∃ d, (d = G.qstepR (G.face^[5] x) ∨ d = G.qstepR x) ∧
      G.arity d = 5 ∧ G.arity (G.edge d) = 5 := by
  have shifted_upper : ∀ n < 6, degree G (G.face^[5] x) n ≤ 6 := by
    intro n hn
    interval_cases n <;>
      simp only [degree_shift,Nat.reduceAdd,degree_period G x six]
    · exact upper 5 (by decide)
    · exact upper 0 (by decide)
    · exact upper 1 (by decide)
    · exact upper 2 (by decide)
    · exact upper 3 (by decide)
    · exact upper 4 (by decide)
  have shifted_pentagon : degree G (G.face^[5] x) 1 = 5 := by
    have at_zero : degree G x 0 = 5 := pentagon
    simpa only [degree_shift,Nat.reduceAdd,degree_period G x six 0] using at_zero
  obtain ⟨d,hd,first,second⟩ := minimal_actual_site G minimal (G.face^[5] x)
    (by simpa only [G.arity_iterate_face] using six) shifted_upper shifted_pentagon
  refine ⟨d,?_,first,second⟩
  rcases hd with left | right
  · exact Or.inl left
  · exact Or.inr (right.trans (congrArg G.qstepR (periodic G x six)))

end
end FourColor.ReferenceP2HexSupply
