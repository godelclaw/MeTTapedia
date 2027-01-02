module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum
public import Mathlib.Data.Fintype.BigOperators

/-!
# Allocating work before the deciding observation

A world has exactly one productive option. At commitment a signal
identifies a class of still possible worlds. Resource is divisible,
with at most one unit per round. A fraction x assigned to the productive
option multiplies resources by r * x. The other fractions yield zero.

The first result characterizes the achievable guarantee under every
possible future. The last result maximizes expected log growth under a
fixed probability law. Both use a deterministic allocation rule.
-/

@[expose] public section

namespace Mettapedia.CognitiveArchitecture.Hedging

open Finset
set_option autoImplicit false

variable {W T : Type*} [Fintype W]

def Budget (x : W → ℝ) : Prop :=
  (∀ i, 0 ≤ x i) ∧ ∑ i, x i ≤ 1

/-- All information available at commitment is in tag. -/
def Guarantees (tag : W → T) (r : W → ℝ) (g : ℝ) (plan : T → W → ℝ) : Prop :=
  (∀ t, Budget (plan t)) ∧ ∀ i, g ≤ r i * plan (tag i) i

section Visible
variable [DecidableEq T]

/-- Buy precisely the minimum needed in each still possible world. -/
noncomputable def reserve (tag : W → T) (r : W → ℝ) (g : ℝ) (t : T) (i : W) : ℝ :=
  if tag i = t then g / r i else 0

noncomputable def required (tag : W → T) (r : W → ℝ) (g : ℝ) (t : T) : ℝ :=
  ∑ i, reserve tag r g t i

theorem reserve_le {tag : W → T} {r : W → ℝ} {g : ℝ} {plan : T → W → ℝ}
    (hr : ∀ i, 0 < r i) (h : Guarantees tag r g plan) (t : T) (i : W) :
    reserve tag r g t i ≤ plan t i := by
  unfold reserve
  split
  next e =>
    subst t
    exact (div_le_iff₀' (hr i)).mpr (h.2 i)
  · exact (h.1 t).1 i

/-- A sharp test for how fine the inherited observation has to be. -/
theorem feasible_iff (tag : W → T) (r : W → ℝ) (g : ℝ)
    (hr : ∀ i, 0 < r i) (hg : 0 ≤ g) :
    (∃ plan, Guarantees tag r g plan) ↔ ∀ t, required tag r g t ≤ 1 := by
  constructor
  · rintro ⟨plan, h⟩ t
    exact le_trans (sum_le_sum (fun i _ => reserve_le hr h t i)) (h.1 t).2
  · intro h
    refine ⟨reserve tag r g, fun t => ⟨fun i => ?_, h t⟩, fun i => ?_⟩
    · unfold reserve
      split
      · exact div_nonneg hg (hr i).le
      · exact le_rfl
    · simpa [reserve] using (div_le_iff₀' (hr i)).mp (le_refl (g / r i))

/-- If two different worlds share a signal, every positive guarantee
funds both before that signal can be refined further. -/
theorem both_positive {tag : W → T} {r : W → ℝ} {g : ℝ} {plan : T → W → ℝ}
    (hr : ∀ i, 0 < r i) (hg : 0 < g) (h : Guarantees tag r g plan)
    {i j : W} (e : tag i = tag j) :
    0 < plan (tag i) i ∧ 0 < plan (tag i) j := by
  have pos (k : W) : 0 < plan (tag k) k := by
    have low := reserve_le hr h (tag k) k
    simp only [reserve, ite_true] at low
    exact lt_of_lt_of_le (div_pos hg (hr k)) low
  exact ⟨pos i, e.symm ▸ pos j⟩

/-- Lower bound on the number of observable messages. An unbalanced
partition can still violate the per-message condition. -/
theorem message_bound [Fintype T] {tag : W → T} {r : W → ℝ} {g : ℝ} {plan : T → W → ℝ}
    (hr : ∀ i, 0 < r i) (hg : 0 ≤ g) (h : Guarantees tag r g plan) :
    ∑ i, g / r i ≤ (Fintype.card T : ℝ) := by
  have cap := (feasible_iff tag r g hr hg).mp ⟨plan, h⟩
  have total := sum_le_sum (s := univ) (fun t _ => cap t)
  unfold required reserve at total
  rw [sum_comm] at total
  simpa using total

/-- A handoff message can split each later observation into at most as
many classes as the message alphabet has values. The sender must already
know enough to choose the right message. -/
theorem handoff_bound {Msg : Type*} [Fintype Msg] [DecidableEq Msg]
    {tag : W → T} {send : W → Msg} {r : W → ℝ} {g : ℝ} {plan : T × Msg → W → ℝ}
    (hr : ∀ i, 0 < r i) (hg : 0 ≤ g)
    (h : Guarantees (fun i => (tag i, send i)) r g plan) (t : T) :
    required tag r g t ≤ (Fintype.card Msg : ℝ) := by
  have cap := (feasible_iff _ _ _ hr hg).mp ⟨plan, h⟩
  have total := sum_le_sum (s := univ) (fun (m : Msg) _ => cap (t, m))
  unfold required reserve at total ⊢
  rw [sum_comm] at total
  have per (i : W) :
      ∑ m : Msg, (if (tag i, send i) = (t, m) then g / r i else 0) =
        if tag i = t then g / r i else 0 := by
    by_cases same : tag i = t <;> simp [same]
  simp_rw [per] at total
  simpa using total

end Visible

/-- A finer signal can always run the coarser plan. -/
theorem refine_signal {tag : W → T} {r : W → ℝ} {g : ℝ} {plan : T → W → ℝ}
    {U : Type*} (fine : W → U) (read : U → T) (agrees : ∀ i, read (fine i) = tag i)
    (h : Guarantees tag r g plan) : Guarantees fine r g (plan ∘ read) := by
  refine ⟨fun t => h.1 (read t), fun i => ?_⟩
  simpa only [Function.comp_apply, agrees] using h.2 i

/-- A summary computed entirely from a signal already available to the
receiver cannot add a guarantee. -/
theorem derived_message {Msg : Type*} (tag : W → T) (encode : T → Msg)
    (r : W → ℝ) (g : ℝ) :
    (∃ plan, Guarantees (fun i => (tag i, encode (tag i))) r g plan) ↔
      ∃ plan, Guarantees tag r g plan := by
  constructor
  · rintro ⟨plan, h⟩
    exact ⟨_, refine_signal tag (fun t => (t, encode t)) (fun _ => rfl) h⟩
  · rintro ⟨plan, h⟩
    exact ⟨_, refine_signal (fun i => (tag i, encode (tag i))) Prod.fst (fun _ => rfl) h⟩

/-- With equal yields, every possible world in the current class costs
the same fraction of the resource. -/
theorem equal_rates [DecidableEq T] (tag : W → T) (r g : ℝ) (hr : 0 < r) (hg : 0 ≤ g) :
    (∃ plan, Guarantees tag (fun _ => r) g plan) ↔
      ∀ t, ((univ.filter fun i => tag i = t).card : ℝ) * g ≤ r := by
  rw [feasible_iff tag _ _ (fun _ => hr) hg]
  apply forall_congr'
  intro t
  unfold required reserve
  rw [← sum_filter, sum_const, nsmul_eq_mul, ← mul_div_assoc, div_le_iff₀ hr, one_mul]

-- The forecast reveals a pair, leaving the decision inside that pair unresolved.
theorem one_bit_enables_growth :
    (¬ ∃ plan, Guarantees (fun _ : Bool × Bool => ()) (fun _ => 3) 1 plan) ∧
    (∃ plan, Guarantees (fun i : Bool × Bool => i.1) (fun _ => 3) (3/2) plan) := by
  constructor
  · rw [feasible_iff _ _ _ (by intros; norm_num) (by norm_num)]
    intro all
    have := all ()
    norm_num [required, reserve, Fintype.sum_prod_type, Fintype.sum_bool] at this
  · rw [feasible_iff _ _ _ (by intros; norm_num) (by norm_num)]
    intro t
    cases t <;> norm_num [required, reserve, Fintype.sum_prod_type, Fintype.sum_bool]

/-- Accumulated factor along one sequence of worlds. The next
allocation may use the entire past and the current signal. -/
noncomputable def growth (tag : W → T) (r : W → ℝ)
    (plan : List W → T → W → ℝ) (past : List W) : List W → ℝ
  | [] => 1
  | i :: rest => (r i * plan past (tag i) i) * growth tag r plan (i :: past) rest

theorem growth_lower {tag : W → T} {r : W → ℝ} {g : ℝ}
    {plan : List W → T → W → ℝ} (hg : 0 ≤ g)
    (safe : ∀ past, Guarantees tag r g (plan past)) (past future : List W) :
    g ^ future.length ≤ growth tag r plan past future := by
  induction future generalizing past with
  | nil => simp [growth]
  | cons i rest ih =>
    rw [List.length_cons, pow_succ', growth]
    exact mul_le_mul ((safe past).2 i) (ih (i :: past)) (pow_nonneg hg _)
      (hg.trans ((safe past).2 i))

section Concentrated
variable [DecidableEq W]

/-- A fixed random tape and arbitrary learning from earlier results are
both allowed. There is no information about the next world. -/
def allIn (choose : List W → W) (past : List W) (_ : Unit) (i : W) : ℝ :=
  if i = choose past then 1 else 0

def winningPath (choose : List W → W) (past : List W) : ℕ → List W
  | 0 => []
  | n+1 => choose past :: winningPath choose (choose past :: past) n

omit [Fintype W] [DecidableEq W] in
theorem winning_length (choose : List W → W) (past : List W) (n : ℕ) :
    (winningPath choose past n).length = n := by
  induction n generalizing past with
  | zero => rfl
  | succ n ih => simp [winningPath, ih]

omit [Fintype W] in
theorem survives_iff (choose : List W → W) {r : W → ℝ}
    (hr : ∀ i, 0 < r i) (past future : List W) :
    growth (fun _ => ()) r (allIn choose) past future ≠ 0 ↔
      future = winningPath choose past future.length := by
  induction future generalizing past with
  | nil => simp [growth, winningPath]
  | cons i future ih =>
    by_cases h : i = choose past
    · subst i
      simp [growth, winningPath, allIn, (hr _).ne', ih]
    · simp [growth, winningPath, allIn, h]

omit [Fintype W] in
/-- Over k equally likely independent worlds per round, exactly one
of the k^n possible sequences survives for each fixed all-in policy. -/
theorem unique_survivor (choose : List W → W) {r : W → ℝ}
    (hr : ∀ i, 0 < r i) (past : List W) (n : ℕ) :
    ∃! xs : List W, xs.length = n ∧
      growth (fun _ => ()) r (allIn choose) past xs ≠ 0 := by
  refine ⟨winningPath choose past n, ⟨winning_length choose past n, ?_⟩, ?_⟩
  · rw [survives_iff choose hr, winning_length]
  · rintro xs ⟨len, h⟩
    rwa [survives_iff choose hr, len] at h

end Concentrated

/-- Sum over all futures, with each sequence counted once. At equal
yields, every fully invested policy has the same average terminal
capital under independent uniform outcomes. -/
theorem total_independent (r : ℝ) (plan : List W → Unit → W → ℝ)
    (full : ∀ past, ∑ i, plan past () i = 1) (past : List W) (n : ℕ) :
    ∑ path : Fin n → W, growth (fun _ => ()) (fun _ => r) plan past (List.ofFn path) =
      r ^ n := by
  induction n generalizing past with
  | zero => simp [growth]
  | succ n ih =>
    rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (n+1) => W)),
      Fintype.sum_prod_type]
    simp only [Fin.consEquiv_apply, List.ofFn_succ, Fin.cons_zero, Fin.cons_succ, growth]
    simp_rw [← mul_sum, ih]
    rw [← sum_mul, ← mul_sum, full, mul_one, pow_succ']

/-- Two worlds with a productive return of three. The two plans have
identical arithmetic means even though only one survives every path. -/
theorem same_mean (choose : List Bool → Bool) (n : ℕ) :
    let mean := fun plan : List Bool → Unit → Bool → ℝ =>
      (∑ path : Fin n → Bool,
        growth (fun _ => ()) (fun _ => 3) plan [] (List.ofFn path)) / 2^n
    mean (allIn choose) = (3/2)^n ∧ mean (fun _ _ _ => 1/2) = (3/2)^n := by
  have full : ∀ past, ∑ i, allIn choose past () i = 1 := by
    intro past
    simp [allIn]
  dsimp only
  rw [total_independent _ _ full, total_independent _ _ (by intro; norm_num [Fintype.sum_bool]),
    div_pow]
  exact ⟨rfl, rfl⟩

/-- With two possible worlds, putting half in each guarantees
multiplication by 3/2 every round, in any order. -/
theorem half_survives (future : List Bool) :
    growth (fun _ => ()) (fun _ => 3) (fun _ _ _ => 1/2) [] future =
      (3/2 : ℝ) ^ future.length := by
  generalize ([] : List Bool) = past
  induction future generalizing past with
  | nil => simp [growth]
  | cons i rest ih => rw [growth, ih, List.length_cons, pow_succ']; ring

/-- An independent lottery over whole policies, each assigned a fixed
real score, has a supported policy scoring at least its mean. A score
may itself summarize a path product or the probability of survival.
The score must stay fixed when the random tape is disclosed. -/
theorem fixed_tape (p score : W → ℝ) (hp : ∀ i, 0 ≤ p i) (one : ∑ i, p i = 1) :
    ∃ i, 0 < p i ∧ ∑ j, p j * score j ≤ score i := by
  let mean := ∑ j, p j * score j
  have pos : ∃ i, 0 < p i := by
    by_contra! none
    have zero := sum_eq_zero (s := univ) (fun i _ => le_antisymm (none i) (hp i))
    exact zero_ne_one (zero.symm.trans one)
  obtain ⟨i, hi⟩ := pos
  by_contra! bad
  have tooSmall : mean < ∑ j, p j * mean := by
    refine sum_lt_sum ?_ ⟨i, mem_univ i, mul_lt_mul_of_pos_left (bad i hi) hi⟩
    intro j _
    rcases (hp j).eq_or_lt with h | h
    · simp [← h]
    · exact (mul_lt_mul_of_pos_left (bad j h) h).le
  rw [← sum_mul, one, one_mul] at tooSmall
  exact lt_irrefl _ tooSmall

/-- Expected one-round log factor, only used at strictly positive
allocations. An allocation of zero is handled by ruin, never log 0. -/
noncomputable def logGrowth (p r x : W → ℝ) : ℝ :=
  ∑ i, p i * Real.log (r i * x i)

private theorem local_bound {p r x : ℝ} (hp : 0 < p) (hr : 0 < r) (hx : 0 < x) :
    p * Real.log (r * x) - p * Real.log (r * p) ≤ x - p ∧
    (x ≠ p → p * Real.log (r * x) - p * Real.log (r * p) < x - p) := by
  have E : p * Real.log (r * x) - p * Real.log (r * p) =
      p * Real.log (x / p) := by
    rw [← mul_sub, ← Real.log_div (mul_pos hr hx).ne' (mul_pos hr hp).ne',
      mul_div_mul_left _ _ hr.ne']
  have D : p * (x / p - 1) = x - p := by
    rw [mul_sub, mul_div_cancel₀ _ hp.ne', mul_one]
  rw [E, ← D]
  exact ⟨mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos hx hp)) hp.le,
    fun h => mul_lt_mul_of_pos_left
      (Real.log_lt_sub_one_of_pos (div_pos hx hp) (fun e => h ((div_eq_one_iff_eq hp.ne').mp e))) hp⟩

/-- Proportional allocation uniquely maximizes expected log growth.
The productive returns can be unequal. The distribution is given. -/
theorem proportional_best {p r x : W → ℝ} (hp : ∀ i, 0 < p i)
    (law : ∑ i, p i = 1) (hr : ∀ i, 0 < r i) (hx : ∀ i, 0 < x i)
    (budget : ∑ i, x i ≤ 1) (diff : x ≠ p) :
    logGrowth p r x < logGrowth p r p := by
  obtain ⟨i, ne⟩ := Function.ne_iff.mp diff
  apply sub_neg.mp
  unfold logGrowth
  rw [← sum_sub_distrib]
  have bound : ∑ j, (x j - p j) ≤ 0 := by
    rw [sum_sub_distrib, law]
    exact sub_nonpos.mpr budget
  refine lt_of_lt_of_le (sum_lt_sum ?_ ⟨i, mem_univ i, ?_⟩) bound
  · intro j _
    exact (local_bound (hp j) (hr j) (hx j)).1
  · exact (local_bound (hp i) (hr i) (hx i)).2 ne

/-- With full support, giving a possible world zero capital means
ruin there. Use bottom for this case. Real.log 0 is not a penalty. -/
noncomputable def rate (p r x : W → ℝ) : WithBot ℝ := by
  classical
  exact if ∀ i, 0 < x i then ↑(logGrowth p r x) else ⊥

theorem missing_rate (p r x : W → ℝ) {i : W} (absent : x i = 0) :
    rate p r x = ⊥ := by
  unfold rate
  split
  next pos => exact False.elim ((pos i).ne absent.symm)
  · rfl

theorem unique_log_optimum {p r x : W → ℝ} (hp : ∀ i, 0 < p i)
    (law : ∑ i, p i = 1) (hr : ∀ i, 0 < r i) (funds : Budget x) (diff : x ≠ p) :
    rate p r x < rate p r p := by
  unfold rate
  simp only [show (∀ i, 0 < p i) = True from eq_true hp, ite_true]
  split
  next hx =>
    exact WithBot.coe_lt_coe.mpr (proportional_best hp law hr hx funds.2 diff)
  · exact WithBot.bot_lt_coe _

end Mettapedia.CognitiveArchitecture.Hedging
