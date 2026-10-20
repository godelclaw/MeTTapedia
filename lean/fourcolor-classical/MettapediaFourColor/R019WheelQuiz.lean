import FourColor.QuizData

/-!
# The R019 quiz supplies an ordered matched wheel

The seven tested face degrees determine a six-sided hub and its complete
cyclic neighbour word. This is recognition only. No configuration repair
certificate is used. R019 has zero-based database index eighteen.
-/

namespace FourColor.R019WheelQuiz

open Equiv Equiv.Perm

def quiz : Quiz := .mk (.askR .qa6 .ask0)
  (.askR .qa6 (.askLR .qa6 (.askR .qa6 (.askR .qa6 (.ask1 .qa5))) (.ask1 .qa5)))

def configuration : Config := theConfigs[18]'(by decide +kernel)

/-- Reuse the pinned quiz compiler check for entries sixteen through
twenty; no reducibility computation is involved. -/
theorem quiz_eq : cfquiz configuration = quiz := by
  have eq := congrArg (fun qs : List (Quiz × Bool) => qs[3]?) qchunk3
  change some (cfquiz configuration, configuration.sym) = some (quiz, true) at eq
  exact congrArg Prod.fst (Option.some.inj eq)

variable {D : Type*} [Finite D] (G : Hypermap D)

omit [Finite D] in
theorem observations (plain : G.Plain) (x : D) (fit : G.Fitqz x quiz) :
    G.arity x = 6 ∧ G.arity (G.edge x) = 6 ∧ G.arity (G.node x) = 6 ∧
    G.arity (G.qstepL (G.node x)) = 6 ∧
    G.arity (G.qstepR (G.qstepL (G.node x))) = 6 ∧
    G.arity (G.qstepR (G.qstepR (G.qstepL (G.node x)))) = 5 ∧
    G.arity (G.qstepR (G.node x)) = 5 := by
  change [6, 6, 6, 6, 6, 5, 5] =
    [G.arity x, G.arity (G.edge x), G.arity (G.qstepR (G.edge x)),
      G.arity (G.qstepL (G.qstepR (G.edge x))),
      G.arity (G.qstepR (G.qstepL (G.qstepR (G.edge x)))),
      G.arity (G.qstepR (G.qstepR (G.qstepL (G.qstepR (G.edge x))))),
      G.arity (G.qstepR (G.qstepR (G.edge x)))] at fit
  have hub : G.qstepR (G.edge x) = G.node x := by
    simp only [Hypermap.qstepR, plain.edge_edge]
  rw [hub] at fit
  simp only [List.cons.injEq, and_true] at fit
  obtain ⟨a, b, c, d, e, f, g⟩ := fit
  exact ⟨a.symm, b.symm, c.symm, d.symm, e.symm, f.symm, g.symm⟩

/-- The quiz's branch point is the actual hub. In its positive cyclic
order the neighbours have degrees six, five, five, six, six, six. -/
theorem wheel (plain : G.Plain) (cubic : G.Cubic) (x : D) (fit : G.Fitqz x quiz) :
    G.arity (G.node x) = 6 ∧
      ∀ i : Fin 6, G.arity (G.edge ((G.face ^ i.val) (G.node x))) =
        if i.val = 1 ∨ i.val = 2 then 5 else 6 := by
  obtain ⟨original, opposite, hub, left6, middle6, end5, right5⟩ :=
    observations G plain x fit
  let h := G.node x
  let P (i : ℕ) := G.edge ((G.face ^ i) h)
  have size : G.arity h = 6 := hub
  change G.arity (G.qstepL h) = 6 at left6
  change G.arity (G.qstepR (G.qstepL h)) = 6 at middle6
  change G.arity (G.qstepR (G.qstepR (G.qstepL h))) = 5 at end5
  change G.arity (G.qstepR h) = 5 at right5
  have period : (G.face ^ 6) h = h := by
    simpa only [Equiv.Perm.iterate_eq_pow, size] using G.iterate_face_arity h
  have down (i : ℕ) : G.qstepR (P (i + 1)) = P i := by
    simp only [P, Hypermap.qstepR, plain.edge_edge, pow_succ',
      Perm.mul_apply, plain.node_face]
  have last : G.edge (G.node h) = (G.face ^ 5) h := by
    apply G.face.injective
    rw [G.nodeK]
    exact (show G.face ((G.face ^ 5) h) = h by
      simpa only [pow_succ', Perm.mul_apply] using period).symm
  have left : G.qstepL h = P 4 := by
    change G.node (G.edge (G.node h)) = _
    rw [last]
    have next : (G.face ^ 5) h = G.face ((G.face ^ 4) h) := by
      rw [show (5 : ℕ) = 4 + 1 from rfl, pow_succ', Perm.mul_apply]
    rw [next]
    exact plain.node_face _
  have a4 : G.arity (P 4) = 6 := by rw [← left]; exact left6
  have a3 : G.arity (P 3) = 6 := by
    rw [left, down 3] at middle6
    exact middle6
  have a2 : G.arity (P 2) = 5 := by
    rw [left, down 3, down 2] at end5
    exact end5
  have a5 : G.arity (P 5) = 6 := by
    change G.arity (G.edge ((G.face ^ 5) h)) = 6
    rw [← last, plain.edge_edge]
    change G.arity (G.node (G.node x)) = 6
    rw [cubic.node_node, G.arity_face]
    exact opposite
  have face_zero : G.face (P 0) = x := by
    change G.face (G.edge (G.node x)) = x
    exact (cubic.node_node (G.node x)).symm.trans (cubic.node_node_node x)
  have a0 : G.arity (P 0) = 6 := by
    have eq := G.arity_face (P 0)
    rw [face_zero] at eq
    exact eq.symm.trans original
  have middle : G.node (G.qstepR h) = G.face h := by
    change G.node (G.node (G.edge h)) = G.face h
    rw [cubic.node_node, plain.edge_edge]
  have face_one : G.face (P 1) = G.qstepR h := by
    change G.face (G.edge (G.face h)) = _
    rw [← middle]
    exact G.nodeK _
  have a1 : G.arity (P 1) = 5 := by
    have eq := G.arity_face (P 1)
    rw [face_one] at eq
    exact eq.symm.trans right5
  refine ⟨hub, ?_⟩
  intro i
  fin_cases i
  · simpa [P] using a0
  · simpa [P] using a1
  · simpa [P] using a2
  · simpa [P] using a3
  · simpa [P] using a4
  · simpa [P] using a5

end FourColor.R019WheelQuiz
