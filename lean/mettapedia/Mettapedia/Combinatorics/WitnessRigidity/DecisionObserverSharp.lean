import Mettapedia.Combinatorics.WitnessRigidity.DecisionObserverExact

/-!
# One price and one hidden state per action can both be necessary
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.DecisionObserver
open Finset JointTest
open scoped Classical

variable {I X Y Z A : Type*} [Fintype X] [Fintype Y] [Fintype Z]
  [Fintype A] [Nonempty A]

noncomputable section

def eraseAll (X : Type*) (_ : X) (_ : Unit) : ℝ := 1

omit [Fintype X] in
theorem erased (X : Type*) : Channel (eraseAll X) := by
  constructor <;> simp [eraseAll]

def penalty (i x a : A) : ℝ := if x = a then (if i = a then -1 else 0) else 0

omit [Nonempty A] [Fintype A] in
theorem diagonal (s : Finset A) (p : A → ℝ) (x a : A) :
    reward penalty s p x a = if x = a ∧ a ∈ s then -p a else 0 := by
  by_cases hx : x = a
  · simp [reward,cost,penalty,hx,mul_ite]
  simp [reward,cost,penalty,hx]

variable {r : Finset A} {w : A → ℝ} {x b : A → A}

omit [Nonempty A] [Fintype A] in
theorem necessary (h : Dispute penalty (eraseAll A) r w () x b)
    (hw : ∀ a, 0 ≤ w a) (a : A) : a ∈ r ∧ 0 < w a ∧ x a = a := by
  have hh := (h a).2
  rw [diagonal,diagonal] at hh
  have hh' : (if x a = b a ∧ b a ∈ r then -w (b a) else 0) ≤ 0 := by
    split
    · exact neg_nonpos.mpr (hw _)
    exact le_rfl
  have hn := hh.trans_le hh'
  split at hn
  next h => exact ⟨h.2,neg_neg_iff_pos.mp hn,h.1⟩
  exact (lt_irrefl _ hn).elim

omit [Nonempty A] in
theorem sharp [Nontrivial A] :
    ¬ Transfers (penalty (A := A)) (coarse penalty (eraseAll A)) 0 := by
  apply (failure_iff (erased A)).mpr
  choose b hb using (fun a : A => exists_ne a)
  refine ⟨univ,fun _ => 1,(),id,b,by simp,fun _ => zero_le_one,fun a => ?_⟩
  rw [diagonal,diagonal]
  simp [eraseAll,(hb a).symm]

end

end Mettapedia.Combinatorics.WitnessRigidity.DecisionObserver
