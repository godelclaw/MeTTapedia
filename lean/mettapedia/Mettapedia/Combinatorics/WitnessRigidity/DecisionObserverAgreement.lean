import Mettapedia.Combinatorics.WitnessRigidity.DecisionObserverChannel

/-!
# Lossless observation and the common maximizer criterion
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.DecisionObserver
open Finset JointTest
open scoped Classical

variable {I X Y Z A : Type*} [Fintype X] [Fintype Y] [Fintype Z]
  [Fintype A] [Nonempty A]

noncomputable section

variable {B : I → X → A → ℝ} {C : I → Y → A → ℝ} {D : I → Z → A → ℝ}
  {t p ε δ : I → ℝ} {s : Finset I}

variable {K : X → Y → ℝ}

theorem Channel.equality (h : Channel K) :
    value B s p ≤ value (coarse B K) s p ↔ ∀ y, Agrees B K s p y := by
  rw [← h.total_ceiling]
  have hh (y) (_ : y ∈ univ) := h.le B s p y
  simp only [h.agrees]
  constructor
  · intro ht y
    exact (sum_eq_sum_iff_of_le hh).mp (le_antisymm (sum_le_sum hh) ht) y (mem_univ _)
  intro ht
  exact sum_le_sum fun y _ => (ht y).ge

theorem lossless_iff (h : Channel K) :
    Transfers B (coarse B K) 0 ↔
      ∀ s p, (∀ i, 0 ≤ p i) → ∀ y, Agrees B K s p y := by
  rw [transfer_iff]
  have hz (s : Finset I) (p : I → ℝ) : cost s p 0 = 0 := by simp [cost]
  simp only [hz,add_zero,h.equality]

/-- At each proposed action there is a compatible history and a strictly
better alternative. -/
def Dispute (B : I → X → A → ℝ) (K : X → Y → ℝ) (s : Finset I) (p : I → ℝ)
    (y : Y) (x : A → X) (b : A → A) :=
  ∀ a, 0 < K (x a) y ∧ reward B s p (x a) a < reward B s p (x a) (b a)

omit [Fintype X] [Fintype Y] in
theorem dispute_iff (y : Y) : ¬ Agrees B K s p y ↔ ∃ x b, Dispute B K s p y x b := by
  constructor
  · intro h
    unfold Agrees at h
    push Not at h
    choose x hx hh using h
    choose b _ hb using fun a => exists_mem_eq_sup' univ_nonempty (reward B s p (x a))
    refine ⟨x,b,fun a => ⟨hx a,?_⟩⟩
    rw [← hb a]
    exact lt_of_le_of_ne (at_most _ _ _ _ _) (hh a)
  rintro ⟨x,b,h⟩ ⟨a,ha⟩
  exact (h a).2.not_ge ((at_most _ _ _ _ _).trans_eq (ha _ (h a).1).symm)

end

end Mettapedia.Combinatorics.WitnessRigidity.DecisionObserver
