import Mettapedia.Combinatorics.WitnessRigidity.JointTestMarginals

/-!
# Prices of decisions made from a finite observation
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.DecisionObserver
open Finset JointTest
open scoped Classical

variable {I X Y Z A : Type*} [Fintype X] [Fintype Y] [Fintype Z]
  [Fintype A] [Nonempty A]

noncomputable section

/-- B i x a includes the weight of the observation in scenario i. -/
def payoff (B : I → X → A → ℝ) (f : X → A) (i : I) := ∑ x, B i x (f x)

def Meets (B : I → X → A → ℝ) (t : I → ℝ) :=
  ∃ q : (X → A) → ℝ, Law q ∧ ∀ i, t i ≤ mean q (fun f => payoff B f i)

def cost (s : Finset I) (p t : I → ℝ) := ∑ i ∈ s, p i * t i

def reward (B : I → X → A → ℝ) (s : Finset I) (p : I → ℝ) (x : X) (a : A) :=
  cost s p (fun i => B i x a)

def best (B : I → X → A → ℝ) (s : Finset I) (p : I → ℝ) (x : X) :=
  univ.sup' univ_nonempty (reward B s p x)

def value (B : I → X → A → ℝ) (s : Finset I) (p : I → ℝ) :=
  ∑ x, best B s p x

variable {B : I → X → A → ℝ} {C : I → Y → A → ℝ} {D : I → Z → A → ℝ}
  {t p ε δ : I → ℝ} {s : Finset I}

omit [Fintype A] [Nonempty A] in
theorem evaluate (B : I → X → A → ℝ) (s : Finset I) (p : I → ℝ) (f : X → A) :
    cost s p (payoff B f) = ∑ x, reward B s p x (f x) := by
  simp only [reward,cost,payoff,mul_sum]
  exact sum_comm

omit [Fintype X] in
theorem at_most (B : I → X → A → ℝ) (s : Finset I) (p : I → ℝ) (x : X) (a : A) :
    reward B s p x a ≤ best B s p x := le_sup' _ (mem_univ _)

theorem bound (B : I → X → A → ℝ) (s : Finset I) (p : I → ℝ) (f : X → A) :
    cost s p (payoff B f) ≤ value B s p := by
  rw [evaluate]
  exact sum_le_sum fun x _ => at_most _ _ _ _ _

theorem attained (B : I → X → A → ℝ) (s : Finset I) (p : I → ℝ) :
    ∃ f, cost s p (payoff B f) = value B s p := by
  choose f _ hf using fun x => exists_mem_eq_sup' univ_nonempty (reward B s p x)
  exact ⟨f,(evaluate _ _ _ _).trans (sum_congr rfl fun x _ => (hf x).symm)⟩

omit [Nonempty A] in
theorem pure (B : I → X → A → ℝ) (f : X → A) : Meets B (payoff B f) := by
  refine ⟨fun g => if f = g then 1 else 0, ⟨?_,?_⟩,?_⟩
  · intro g
    split <;> simp
  · simp
  intro i
  simp [mean,ite_mul]

end

end Mettapedia.Combinatorics.WitnessRigidity.DecisionObserver
