import FourColor.QuizData

/-!
# The R024 quiz supplies four consecutive pentagons at a degree-seven hub

The quiz asks exactly five arities. Cubic face traversal places its four
degree-five observations consecutively around the degree-seven face.
Rebasing at the next face dart puts them at positions three through six.
This is recognition, without the original reducibility certificate.
-/

namespace FourColor.R024FanQuiz

open Equiv Equiv.Perm

def quiz : Quiz := .mk (.askR .qa7 .ask0)
  (.askR .qa5 (.askR .qa5 (.askR .qa5 (.ask1 .qa5))))

def configuration : Config := theConfigs[23]'(by decide +kernel)

theorem quiz_eq : cfquiz configuration = quiz := by
  have eq := congrArg (fun qs : List (Quiz × Bool) => qs[3]?) qchunk4
  change some (cfquiz configuration,configuration.sym) = some (quiz,true) at eq
  exact congrArg Prod.fst (Option.some.inj eq)

variable {D : Type*} [Finite D] (G : Hypermap D)

omit [Finite D] in
theorem observations (plain : G.Plain) (x : D) (fit : G.Fitqz x quiz) :
    G.arity x = 7 ∧ G.arity (G.edge x) = 5 ∧ G.arity (G.node x) = 5 ∧
      G.arity (G.qstepR (G.node x)) = 5 ∧
      G.arity (G.qstepR (G.qstepR (G.node x))) = 5 := by
  change [7,5,5,5,5] = [G.arity x,G.arity (G.edge x),
    G.arity (G.qstepR (G.edge x)),G.arity (G.qstepR (G.qstepR (G.edge x))),
    G.arity (G.qstepR (G.qstepR (G.qstepR (G.edge x))))] at fit
  have hub : G.qstepR (G.edge x) = G.node x := by
    simp only [Hypermap.qstepR,plain.edge_edge]
  rw [hub] at fit
  simp only [List.cons.injEq,and_true] at fit
  obtain ⟨a,b,c,d,e⟩ := fit
  exact ⟨a.symm,b.symm,c.symm,d.symm,e.symm⟩

theorem wheel (plain : G.Plain) (x : D) (fit : G.Fitqz x quiz) :
    G.arity (G.face x) = 7 ∧ ∀ i : Fin 4,
      G.arity (G.edge ((G.face ^ (i.val+3)) (G.face x))) = 5 := by
  obtain ⟨size,a0,right,middle,left⟩ := observations G plain x fit
  let P (i : ℕ) := G.edge ((G.face ^ i) x)
  have period : (G.face ^ 7) x = x := by
    simpa only [Equiv.Perm.iterate_eq_pow,size] using G.iterate_face_arity x
  have down (i : ℕ) : G.qstepR (P (i+1)) = P i := by
    simp only [P,Hypermap.qstepR,plain.edge_edge,pow_succ',
      Perm.mul_apply,plain.node_face]
  have last : G.edge (G.node x) = (G.face ^ 6) x := by
    apply G.face.injective
    rw [G.nodeK]
    exact (show G.face ((G.face ^ 6) x) = x by
      simpa only [show (7 : ℕ) = 6+1 from rfl,pow_succ',Perm.mul_apply] using period).symm
  have first : G.node x = P 6 := by
    change G.node x = G.edge ((G.face ^ 6) x)
    rw [← last,plain.edge_edge]
  have a6 : G.arity (P 6) = 5 := by rw [← first]; exact right
  have a5 : G.arity (P 5) = 5 := by rw [first,down 5] at middle; exact middle
  have a4 : G.arity (P 4) = 5 := by rw [first,down 5,down 4] at left; exact left
  have advance (k : ℕ) : (G.face ^ k) (G.face x) = (G.face ^ (k+1)) x := by
    rw [pow_succ,Perm.mul_apply]
  refine ⟨(G.arity_face x).trans size,?_⟩
  intro i
  fin_cases i
  · simpa only [advance] using a4
  · simpa only [advance] using a5
  · simpa only [advance] using a6
  · rw [advance,period]
    exact a0

end FourColor.R024FanQuiz
