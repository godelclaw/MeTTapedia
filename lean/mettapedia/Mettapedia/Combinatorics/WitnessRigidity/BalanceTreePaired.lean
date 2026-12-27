import Mettapedia.Combinatorics.WitnessRigidity.BalanceTreeCondition

/-!
# Any minimum list of two-sided local tests has exponential loss under errors
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.BalanceTree
open Finset JointTest FairCube
open scoped Classical

variable {I : Type*}

noncomputable section

variable {J : Type*} [Fintype I] [Fintype J] {w : Table I} {V : J → I × Vec I × Vec I}

def schedule (V : J → I × Vec I × Vec I) : Schedule I (J × Bool) where
  start z := ((V z.1).2.1,if z.2 then flip (V z.1).1 (V z.1).2.2 else (V z.1).2.2)
  dir z := (V z.1).1

def checks (V : J → I × Vec I × Vec I) (w : Table I) (j : J) :=
  (left w (V j).1 (V j).2.1 (V j).2.2, right w (V j).1 (V j).2.1 (V j).2.2)

def score (V : J → I × Vec I × Vec I) (w : Table I) :=
  ∑ j, defect w (V j).1 (V j).2.1 (V j).2.2

omit [Fintype I] in
theorem score_eq (V : J → I × Vec I × Vec I) (w : Table I) :
    score V w = cost (schedule V) w := by
  rw [cost,Fintype.sum_prod_type]
  apply sum_congr rfl
  intro j _
  simp [identity,gradients,gradient,Function.uncurry,
    schedule,Schedule.finish,move,twice,add_comm]

omit [Fintype I] [Fintype J] in
theorem response (V : J → I × Vec I × Vec I) (w : Table I) (j : J) :
    checks V w j =
      (gradients (schedule V) w (j,false) + gradients (schedule V) w (j,true),
       gradients (schedule V) w (j,false) - gradients (schedule V) w (j,true)) := by
  apply Prod.ext <;>
    simp [checks,left,right,gradients,gradient,Function.uncurry,schedule,Schedule.finish,
      move,twice] <;> ring

def Correct (V : J → I × Vec I × Vec I) :=
  ∀ w, Positive w → total w = 1 → weights w = weights (flat I) →
    checks V w = checks V (flat I) → Fair w

omit [Fintype J] in
theorem detects (h : Correct V) : Detects (gradients (schedule V)) := by
  intro w hw ht hd hg
  apply h w hw ht hd
  funext j
  rw [response,response,hg]

theorem ill_conditioned (h : Correct V) (hn : Fintype.card J = Fintype.card (Window I))
    (hp : 1 < Fintype.card (Vec I)) :
    ∃ v, Positive v ∧ total v = 1 ∧ weights v = weights (flat I) ∧ 0 < score V v ∧
      ∀ w, Fair w → (size I - 1) * score V v ≤ (Fintype.card I : ℝ) * distance v w := by
  simp_rw [score_eq]
  exact unstable (detects h) (by simp [hn]) hp

end

end Mettapedia.Combinatorics.WitnessRigidity.BalanceTree
