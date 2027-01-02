module

public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Finset.Max
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

/-!
# The price of racing to a verified result

Each case fixes the task, deadline and observations. A success is an
accepted answer by that deadline. Pair the solo results and the joint
result on the same cases. Marginal solve rates alone do not determine
the gain from a race. Rewards and costs use common units.

The ideal portfolio uses the union of solo successes. In a joint run
contention can lose successes and cooperation can add new ones. The
cancellation lemmas address fixed arrival times of verified results.
-/

@[expose] public section

namespace Mettapedia.CognitiveArchitecture.PriceOfRacing

open Finset
set_option autoImplicit false

variable {W I : Type*} [Fintype W]

abbrev Wins (W : Type*) := W → Bool

/-- Uniform test cases can use unit weights for counts or weights
summing to one for a success probability. -/
def value (w : W → ℚ) (a : Wins W) : ℚ :=
  ∑ t, if a t then w t else 0

def either (a b : Wins W) : Wins W := fun t => a t || b t
def only (a b : Wins W) : Wins W := fun t => a t && !b t

theorem union_value (w : W → ℚ) (a b : Wins W) :
    value w (either a b) = value w a + value w (only b a) := by
  unfold value
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro t _
  cases ha : a t <;> cases hb : b t <;> simp [either, only, ha, hb]

theorem difference (w : W → ℚ) (a b : Wins W) :
    value w a - value w b = value w (only a b) - value w (only b a) := by
  have eq : either a b = either b a := by
    funext t
    exact Bool.or_comm _ _
  have both := union_value w a b
  rw [eq, union_value] at both
  linarith

/-- The extra cost is measured relative to the better solo plan.
The two solo plans have equal cost in this comparison. -/
def gain (w : W → ℚ) (a b joint : Wins W) (fee : ℚ) : ℚ :=
  value w joint - max (value w a) (value w b) - fee

theorem ideal_gain (w : W → ℚ) (a b : Wins W) (fee : ℚ) :
    gain w a b (either a b) fee =
      min (value w (only a b)) (value w (only b a)) - fee := by
  unfold gain
  rw [union_value]
  have h := difference w a b
  rcases le_total (value w a) (value w b) with le | le
  · rw [max_eq_right le, min_eq_left (by linarith)]
    linarith
  · rw [max_eq_left le, min_eq_right (by linarith)]
    ring

/-- The gain is exact for paired observations. It separates new joint
successes from lost solo successes without assigning their causes. -/
theorem joint_gain (w : W → ℚ) (a b joint : Wins W) (fee : ℚ) :
    gain w a b joint fee =
      min (value w (only a b)) (value w (only b a))
      + value w (only joint (either a b))
      - value w (only (either a b) joint) - fee := by
  have h := ideal_gain w a b fee
  have d := difference w joint (either a b)
  unfold gain at *
  linarith

/-- If no joint-only success occurs, losses are a one-sided penalty. -/
theorem pays_with_contention (w : W → ℚ) (a b joint : Wins W) (fee : ℚ)
    (no_new : ∀ t, joint t = true → either a b t = true) :
    0 < gain w a b joint fee ↔
      fee + value w (only (either a b) joint) <
        min (value w (only a b)) (value w (only b a)) := by
  have no_gain : value w (only joint (either a b)) = 0 := by
    apply sum_eq_zero
    intro t _
    cases h : joint t with
    | false => simp [only, h]
    | true => simp [only, h, no_new t h]
  rw [joint_gain, no_gain]
  constructor <;> intro h <;> linarith

/-- A fallback runs on the chosen cases. Its results are measured with
the time remaining after the first attempt. Only additional wins count. -/
def escalate (base trigger late : Wins W) : Wins W :=
  either base (fun t => trigger t && late t)

theorem escalation_pays (w : W → ℚ) (base trigger late : Wins W) (price : ℚ) :
    value w base < value w (escalate base trigger late) - price * value w trigger ↔
      price * value w trigger < value w (only (fun t => trigger t && late t) base) := by
  unfold escalate
  rw [union_value]
  constructor <;> intro h <;> linarith

/-- Ideal deadline coverage of an arbitrary finite collection of workers. -/
def covered (wins : I → Wins W) (s : Finset I) : Wins W :=
  fun t => decide (∃ i ∈ s, wins i t = true)

omit [Fintype W] in
theorem covered_mono (wins : I → Wins W) {s u : Finset I} (sub : s ⊆ u)
    {t : W} (h : covered wins s t = true) : covered wins u t = true := by
  simp only [covered, decide_eq_true_eq] at h ⊢
  obtain ⟨i, hi, done⟩ := h
  exact ⟨i, sub hi, done⟩

section Portfolio
variable [DecidableEq I]

theorem marginal (w : W → ℚ) (wins : I → Wins W) (s : Finset I) (i : I) :
    value w (covered wins (insert i s)) - value w (covered wins s) =
      value w (only (wins i) (covered wins s)) := by
  have eq : covered wins (insert i s) = either (covered wins s) (wins i) := by
    funext t
    simp [covered, either, Bool.or_comm]
  rw [eq, union_value]
  ring

/-- Diminishing returns require no independent-failure assumption.
Contention and shared computation can invalidate this conclusion for
actual joint runs. -/
theorem diminishing (w : W → ℚ) (hw : ∀ t, 0 ≤ w t) (wins : I → Wins W)
    {s u : Finset I} (sub : s ⊆ u) (i : I) :
    value w (covered wins (insert i u)) - value w (covered wins u) ≤
      value w (covered wins (insert i s)) - value w (covered wins s) := by
  rw [marginal, marginal]
  apply sum_le_sum
  intro t _
  have mono := covered_mono wins sub (t := t)
  cases hs : covered wins s t <;> cases hu : covered wins u t <;>
    cases hi : wins i t <;> simp_all [only]

end Portfolio

section Cancellation

/-- A missing result has its timestamp beyond the deadline. The clock
records acceptance by the verifier, even when a proposal arrived earlier.
The empty pool waits until the deadline. -/
def stop (s : Finset I) (verified : I → ℕ) (deadline : ℕ) : ℕ :=
  (insert deadline (s.image verified)).min' ⟨deadline, mem_insert_self _ _⟩

theorem stop_le (s : Finset I) (verified : I → ℕ) (deadline : ℕ) :
    stop s verified deadline ≤ deadline :=
  min'_le _ _ (mem_insert_self _ _)

/-- Stopping on the first verified success preserves success by the deadline.
The same arrival times are used on both sides. -/
theorem cancel_iff (s : Finset I) (verified : I → ℕ) (deadline : ℕ) :
    (∃ i ∈ s, verified i ≤ stop s verified deadline) ↔
      ∃ i ∈ s, verified i ≤ deadline := by
  constructor
  · rintro ⟨i, hi, h⟩
    exact ⟨i, hi, h.trans (stop_le s verified deadline)⟩
  · intro met
    have mem : stop s verified deadline ∈ insert deadline (s.image verified) :=
      min'_mem _ _
    rcases mem_insert.mp mem with eq | hit
    · simpa only [eq] using met
    · obtain ⟨i, hi, eq⟩ := mem_image.mp hit
      exact ⟨i, hi, eq.le⟩

/-- Charge only work already performed. Shutdown costs, work that cannot
be interrupted and delayed starts need separate measurements. -/
def work (s : Finset I) (duration : I → ℕ) (cutoff : ℕ) : ℕ :=
  ∑ i ∈ s, min (duration i) cutoff

theorem cancel_work_le (s : Finset I) (verified duration : I → ℕ) (d : ℕ) :
    work s duration (stop s verified d) ≤ work s duration d := by
  apply sum_le_sum
  intro i _
  exact min_le_min le_rfl (stop_le s verified d)

theorem cancellation_saves_iff (s : Finset I) (verified duration : I → ℕ) (d : ℕ) :
    work s duration (stop s verified d) < work s duration d ↔
      stop s verified d < d ∧ ∃ i ∈ s, stop s verified d < duration i := by
  have le := stop_le s verified d
  constructor
  · intro saved
    have lt : stop s verified d < d := by
      by_contra! h
      rw [le.antisymm h] at saved
      exact (lt_irrefl _ saved)
    refine ⟨lt, ?_⟩
    by_contra! h
    apply (not_lt_of_ge _ saved)
    apply sum_le_sum
    intro i hi
    rw [min_eq_left (h i hi), min_eq_left ((h i hi).trans le)]
  · rintro ⟨lt, i, hi, longer⟩
    refine sum_lt_sum (fun j _ => min_le_min le_rfl le) ⟨i, hi, ?_⟩
    rw [min_eq_right longer.le]
    exact lt_min longer lt

/-- One worker supplies an early invalid proposal. Stopping there loses
the second worker's timely verified answer. -/
theorem first_proposal_can_lose :
    let raw := fun i : Bool => if i then 1 else 2
    let verified := fun i : Bool => if i then 4 else 2
    (∃ i ∈ (univ : Finset Bool), verified i ≤ 3) ∧
    ¬ ∃ i ∈ (univ : Finset Bool), verified i ≤ stop univ raw 3 := by decide

end Cancellation

/-- Identical solo rates, opposite incentives. With cost 1/10 the
complementary pair earns 2/5 extra, the duplicate pair loses 1/10. -/
theorem same_rates_opposite_decision :
    let w := fun _ : Bool => (1/2 : ℚ)
    value w id = value w Bool.not ∧
    gain w id Bool.not (either id Bool.not) (1/10) = 2/5 ∧
    gain w id id (either id id) (1/10) = -(1/10) := by
  norm_num [gain, value, either, Fintype.sum_bool]

end Mettapedia.CognitiveArchitecture.PriceOfRacing
