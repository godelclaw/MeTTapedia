import Mettapedia.Combinatorics.WitnessRigidity.DecisionObserverDual

/-!
# The price gap is a sum of local losses under a stochastic observation
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.DecisionObserver
open Finset JointTest
open scoped Classical

variable {I X Y Z A : Type*} [Fintype X] [Fintype Y] [Fintype Z]
  [Fintype A] [Nonempty A]

noncomputable section

variable {B : I → X → A → ℝ} {C : I → Y → A → ℝ} {D : I → Z → A → ℝ}
  {t p ε δ : I → ℝ} {s : Finset I}

structure Channel (K : X → Y → ℝ) : Prop where
  nn : ∀ x y, 0 ≤ K x y
  total : ∀ x, ∑ y, K x y = 1

variable {K : X → Y → ℝ}

def coarse (B : I → X → A → ℝ) (K : X → Y → ℝ) (i : I) (y : Y) (a : A) :=
  ∑ x, K x y * B i x a

def ceiling (B : I → X → A → ℝ) (K : X → Y → ℝ) (s : Finset I) (p : I → ℝ) (y : Y) :=
  ∑ x, K x y * best B s p x

omit [Fintype Y] [Fintype A] [Nonempty A] in
theorem evaluate_coarse (B : I → X → A → ℝ) (K : X → Y → ℝ)
    (s : Finset I) (p : I → ℝ) (y : Y) (a : A) :
    reward (coarse B K) s p y a = ∑ x, K x y * reward B s p x a := by
  simp only [reward,cost,coarse,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_left_comm ..

theorem Channel.total_ceiling (h : Channel K) (B : I → X → A → ℝ) (s : Finset I) (p : I → ℝ) :
    ∑ y, ceiling B K s p y = value B s p := by
  unfold ceiling
  rw [sum_comm]
  simp only [← sum_mul,h.total,one_mul,value]

theorem Channel.le (h : Channel K) (B : I → X → A → ℝ) (s : Finset I) (p : I → ℝ) (y : Y) :
    best (coarse B K) s p y ≤ ceiling B K s p y := by
  apply sup'_le
  intro a _
  rw [evaluate_coarse]
  exact sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (at_most B s p x a) (h.nn x y)

theorem Channel.reverse (h : Channel K) (B : I → X → A → ℝ) :
    Transfers (coarse B K) B 0 := by
  apply transfer_iff.mpr
  intro s p _
  rw [← h.total_ceiling]
  simp only [cost,Pi.zero_apply,mul_zero,sum_const_zero,add_zero]
  exact sum_le_sum fun y _ => h.le B s p y

def Agrees (B : I → X → A → ℝ) (K : X → Y → ℝ) (s : Finset I) (p : I → ℝ) (y : Y) :=
  ∃ a, ∀ x, 0 < K x y → reward B s p x a = best B s p x

theorem Channel.agrees (h : Channel K) (y : Y) :
    Agrees B K s p y ↔ best (coarse B K) s p y = ceiling B K s p y := by
  constructor
  · rintro ⟨a,ha⟩
    refine le_antisymm (h.le _ _ _ _) ?_
    apply le_trans _ (at_most _ _ _ _ a)
    rw [evaluate_coarse]
    apply sum_le_sum
    intro x _
    rcases (h.nn x y).eq_or_lt with he|hp
    · simp [← he]
    rw [ha x hp]
  intro he
  obtain ⟨a,_,ha⟩ := exists_mem_eq_sup' univ_nonempty (reward (coarse B K) s p y)
  have hh := ha.symm.trans he
  rw [evaluate_coarse] at hh
  have ht := (sum_eq_sum_iff_of_le (s := univ) (fun x _ =>
    mul_le_mul_of_nonneg_left (at_most B s p x a) (h.nn x y))).mp hh
  exact ⟨a,fun x hx => mul_left_cancel₀ hx.ne' (ht x (mem_univ _))⟩

end

end Mettapedia.Combinatorics.WitnessRigidity.DecisionObserver
