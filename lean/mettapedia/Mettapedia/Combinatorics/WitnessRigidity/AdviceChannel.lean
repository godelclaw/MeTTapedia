import Mettapedia.Combinatorics.WitnessRigidity.PercentEntropy

/-!
# Finite correlated choices and successful observations
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.AdviceChannel
open Finset CrossRead CrossMass SkipLaw
open scoped Classical

noncomputable section

variable {A X : Type*} [Fintype A] [Fintype X] {J : A → X → ℝ}
variable {E : A → X → Prop} {R : A → ℝ} {a : A} {x : X}

/-- A joint law on a choice and an observed input. -/
structure Joint (J : A → X → ℝ) : Prop where
  pos : ∀ a x, 0 ≤ J a x
  total : mass J = 1

def choice (J : A → X → ℝ) (a : A) := ∑ x, J a x
def input (J : A → X → ℝ) (x : X) := ∑ a, J a x

def information (J : A → X → ℝ) :=
  ∑ a, ∑ x, J a x * Real.log (J a x / (choice J a * input J x))

def success (J : A → X → ℝ) (E : A → X → Prop) := ∑ a, bulk (J a) (E a)

def entropy (p : ℝ) := -(p * Real.log p + (1-p) * Real.log (1-p))

theorem Joint.choices (h : Joint J) : Distribution (choice J) :=
  ⟨fun a => sum_nonneg (fun x _ => h.pos a x),h.total⟩

theorem Joint.inputs (h : Joint J) : Distribution (input J) :=
  ⟨fun x => sum_nonneg (fun a _ => h.pos a x),
    by unfold input; rw [sum_comm]; exact h.total⟩

theorem Joint.le_choice (h : Joint J) (a : A) (x : X) : J a x ≤ choice J a :=
  single_le_sum (f := J a) (fun i _ => h.pos a i) (mem_univ x)

theorem Joint.le_input (h : Joint J) (a : A) (x : X) : J a x ≤ input J x :=
  single_le_sum (f := fun i => J i x) (fun i _ => h.pos i x) (mem_univ a)

theorem Joint.event_le (h : Joint J) (E : A → X → Prop) (a : A) (x : X) :
    keep (J a) (E a) x ≤ success J E :=
  (single_le_sum (f := keep (J a) (E a)) (fun _ _ => keep_pos (h.pos a) _ _) (mem_univ x)).trans
    (single_le_sum (f := fun i => bulk (J i) (E i))
      (fun i _ => bulk_pos (h.pos i) _) (mem_univ a))

theorem Joint.nonneg (h : Joint J) (E : A → X → Prop) : 0 ≤ success J E :=
  sum_nonneg (fun a _ => bulk_pos (h.pos a) _)

theorem Joint.complement (h : Joint J) (E : A → X → Prop) :
    success J (fun a x => ¬ E a x) = 1 - success J E := by
  rw [eq_sub_iff_add_eq,← h.total]
  unfold success bulk mass
  rw [← sum_add_distrib]
  refine sum_congr rfl fun a _ => ?_
  rw [← sum_add_distrib]
  exact sum_congr rfl fun x _ => by by_cases he : E a x <;> simp [keep,he]

theorem Joint.event_cost (h : Joint J) (E : A → X → Prop) {a : A} {x : X}
    (hx : 0 < J a x) :
    (E a x → 0 < success J E) ∧ (¬ E a x → 0 < 1 - success J E) := by
  constructor
  · intro he
    simpa [keep,he] using lt_of_lt_of_le hx
      (show J a x ≤ success J E by simpa [keep,he] using h.event_le E a x)
  · intro he
    rw [← h.complement E]
    exact hx.trans_le (by simpa [keep,he] using h.event_le (fun a x => ¬ E a x) a x)

end

end Mettapedia.Combinatorics.WitnessRigidity.AdviceChannel
