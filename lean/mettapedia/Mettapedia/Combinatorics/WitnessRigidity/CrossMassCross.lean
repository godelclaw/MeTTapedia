import Mettapedia.Combinatorics.WitnessRigidity.CrossMassGram

/-!
# An arbitrary compatibility relation needs only the supported four-cycles
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.CrossMass
open Finset
open scoped Classical

variable {A B : Type*}

noncomputable section

variable [Fintype A] [Fintype B]
variable {M : A → B → ℝ} {E : A → B → Prop}

def partner (E : A → B → Prop) (P : A → B → ℝ) (a : A) (b : B) :=
  ∑ c, ∑ d, if E a d ∧ E c b then P c d else 0

def crossing (E : A → B → Prop) (P : A → B → ℝ) :=
  ∑ a, ∑ b, P a b * partner E P a b

def square (M : A → B → ℝ) (a : A) (b : B) := M a b ^ 2

def term (E : A → B → Prop) (P : A → B → ℝ) (a c : A) (b d : B) :=
  P a b * (if E a d ∧ E c b then P c d else 0)

def block (E : A → B → Prop) (P : A → B → ℝ) (b d : B) :=
  ∑ a, ∑ c, term E P a c b d

theorem crossing_eq (E : A → B → Prop) (P : A → B → ℝ) :
    crossing E P = ∑ b, ∑ d, block E P b d := by
  simp only [crossing,partner,mul_sum,block,term]
  rw [sum_comm]
  apply sum_congr rfl
  intro b _
  simp_rw [sum_comm (f := fun c d => P _ b * (if E _ d ∧ E c b then P c d else 0))]
  rw [sum_comm]

omit [Fintype A] [Fintype B] in
theorem pair (h : ∀ a b, M a b ≠ 0 → E a b) (a c : A) (b d : B) :
    2 * ((M a b * M a d) * (M c b * M c d)) ≤
      term E (square M) a c b d + term E (square M) a c d b := by
  have he (a c : A) (b d : B) : 0 ≤ term E (square M) a c b d := by
    unfold term square
    split <;> positivity
  by_cases hn : M a b = 0 ∨ M a d = 0 ∨ M c b = 0 ∨ M c d = 0
  · have hh := add_nonneg (he a c b d) (he a c d b)
    rcases hn with hn|hn|hn|hn <;> simpa [hn] using hh
  push Not at hn
  obtain ⟨hb,hd,hb',hd'⟩ := hn
  simp only [term,square,h _ _ hb,h _ _ hd,h _ _ hb',h _ _ hd',and_self,ite_true]
  nlinarith only [sq_nonneg (M a b * M c d - M a d * M c b)]

theorem fourth_le (h : ∀ a b, M a b ≠ 0 → E a b) :
    fourth M ≤ crossing E (square M) := by
  let g := block E (square M)
  have he (b d : B) : 2 * gram M b d ^ 2 ≤ g b d + g d b := by
    rw [gram,sq,sum_mul_sum]
    simp only [g,block,mul_sum,← sum_add_distrib]
    exact sum_le_sum fun a _ => sum_le_sum fun c _ => pair h a c b d
  have hh := sum_le_sum (s := univ) (fun b _ => sum_le_sum (s := univ) (fun d _ => he b d))
  simp only [← mul_sum,sum_add_distrib] at hh
  rw [sum_comm (f := fun b d => g d b)] at hh
  rw [crossing_eq]
  change fourth M ≤ ∑ b, ∑ d, g b d
  unfold fourth
  linarith

end

end Mettapedia.Combinatorics.WitnessRigidity.CrossMass
