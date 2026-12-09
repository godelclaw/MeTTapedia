import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

/-!
# Goal attention that cannot see the work

A goal kernel keeps a short-term importance (STI) for every goal. At each wake it
multiplies every goal's STI by a decay factor `d` and then, when the total is over a
budget, multiplies them all by one common factor. Nothing in that rule depends on which
goal was worked on: a goal's STI goes up only when the agent rewrites it by hand.

The first part proves that such a rule is useless as an account of current work,
whatever its decay factor and budget:

* `blind_run_work_independent`: the STI of every goal after any number of wakes is the
  same whatever goals were worked on in between;
* `blind_run_order`: a goal that starts below another stays below it forever, however
  much it is worked on and however long the other is ignored;
* `blind_run_tendsto_zero`, `blind_worked_goal_falls_below`: a goal worked on at every
  wake still decays to zero, so it falls below any threshold, a cull threshold included.

`godelclawStep` is the rule as godelclaw's goal kernel runs it (decay by `19/20`, then
scaling down to a budget), and the `godelclaw_*` theorems apply the first part to it.

The second part repairs the rule with a stimulus: after the decay and the scaling, the
goal worked on gets `σ` more, capped at `1`. Then

* `focus_floor`: the goal just worked on has STI at least `min 1 σ`, so a stimulus of at
  least the cull threshold keeps it from ever being marked for culling;
* `focus_idle`: a goal that is not worked on still decays;
* `focus_run_overtakes`: a goal worked on at every wake eventually ranks above every goal
  that is never worked on;
* `focus_informative`: different work leaves different attention.
-/

set_option autoImplicit false

namespace Mettapedia.CognitiveArchitecture.GoalAttention

open Filter Topology

variable {ι : Type*}

/-- One wake of a goal kernel that is told which goal was worked on. -/
abbrev Step (ι : Type*) := ι → (ι → ℝ) → ι → ℝ

/-- STI after `n` wakes, starting from `s`, when the goal worked on at wake `k` is `w k`. -/
def run (step : Step ι) (w : ℕ → ι) : ℕ → (ι → ℝ) → ι → ℝ
  | 0, s => s
  | n + 1, s => step (w n) (run step w n s)

@[simp] theorem run_zero (step : Step ι) (w : ℕ → ι) (s : ι → ℝ) : run step w 0 s = s := rfl

@[simp] theorem run_succ (step : Step ι) (w : ℕ → ι) (n : ℕ) (s : ι → ℝ) :
    run step w (n + 1) s = step (w n) (run step w n s) := rfl

/-! ## The rule that ignores the work -/

/-- Decay every goal by `d`, then multiply all of them by `κ` of the decayed values (the
budget scaling). The goal worked on is not used. -/
def blindStep (d : ℝ) (κ : (ι → ℝ) → ℝ) : Step ι :=
  fun _ s g => κ (fun x => d * s x) * (d * s g)

/-- Whatever was worked on, attention evolves the same way. -/
theorem blind_run_work_independent (d : ℝ) (κ : (ι → ℝ) → ℝ) (w w' : ℕ → ι) (n : ℕ)
    (s : ι → ℝ) : run (blindStep d κ) w n s = run (blindStep d κ) w' n s := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [run_succ, ih]; rfl

/-- A goal below another stays below it, for every pattern of work. In particular a goal
worked on at every wake never overtakes one that is never worked on. -/
theorem blind_run_order (d : ℝ) (κ : (ι → ℝ) → ℝ) (hd : 0 < d) (hκ : ∀ s, 0 < κ s)
    (w : ℕ → ι) (s : ι → ℝ) {g h : ι} (hgh : s g < s h) (n : ℕ) :
    run (blindStep d κ) w n s g < run (blindStep d κ) w n s h := by
  induction n with
  | zero => simpa using hgh
  | succ n ih =>
    simp only [run_succ, blindStep]
    exact mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left ih hd) (hκ _)

theorem blind_run_bounds (d : ℝ) (κ : (ι → ℝ) → ℝ) (hd : 0 ≤ d) (hκ0 : ∀ s, 0 ≤ κ s)
    (hκ1 : ∀ s, κ s ≤ 1) (w : ℕ → ι) (s : ι → ℝ) (g : ι) (hs : 0 ≤ s g) (n : ℕ) :
    0 ≤ run (blindStep d κ) w n s g ∧ run (blindStep d κ) w n s g ≤ d ^ n * s g := by
  induction n with
  | zero => simpa using hs
  | succ n ih =>
    obtain ⟨h0, h1⟩ := ih
    simp only [run_succ, blindStep]
    have hdx : 0 ≤ d * run (blindStep d κ) w n s g := mul_nonneg hd h0
    refine ⟨mul_nonneg (hκ0 _) hdx, ?_⟩
    calc κ _ * (d * run (blindStep d κ) w n s g)
        ≤ 1 * (d * run (blindStep d κ) w n s g) := mul_le_mul_of_nonneg_right (hκ1 _) hdx
      _ = d * run (blindStep d κ) w n s g := one_mul _
      _ ≤ d * (d ^ n * s g) := mul_le_mul_of_nonneg_left h1 hd
      _ = d ^ (n + 1) * s g := by ring

/-- Every goal decays to zero, including one worked on at every wake. -/
theorem blind_run_tendsto_zero (d : ℝ) (κ : (ι → ℝ) → ℝ) (hd0 : 0 ≤ d) (hd1 : d < 1)
    (hκ0 : ∀ s, 0 ≤ κ s) (hκ1 : ∀ s, κ s ≤ 1) (w : ℕ → ι) (s : ι → ℝ) (g : ι)
    (hs : 0 ≤ s g) :
    Tendsto (fun n => run (blindStep d κ) w n s g) atTop (𝓝 0) := by
  have hpow : Tendsto (fun n : ℕ => d ^ n * s g) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hd0 hd1).mul_const (s g)
  exact squeeze_zero (fun n => (blind_run_bounds d κ hd0 hκ0 hκ1 w s g hs n).1)
    (fun n => (blind_run_bounds d κ hd0 hκ0 hκ1 w s g hs n).2) hpow

/-- A goal worked on at every wake falls below any positive threshold and stays there. -/
theorem blind_worked_goal_falls_below (d : ℝ) (κ : (ι → ℝ) → ℝ) (hd0 : 0 ≤ d) (hd1 : d < 1)
    (hκ0 : ∀ s, 0 ≤ κ s) (hκ1 : ∀ s, κ s ≤ 1) (s : ι → ℝ) (g : ι) (hs : 0 ≤ s g)
    {θ : ℝ} (hθ : 0 < θ) :
    ∃ N, ∀ n ≥ N, run (blindStep d κ) (fun _ => g) n s g < θ :=
  eventually_atTop.1 <|
    (blind_run_tendsto_zero d κ hd0 hd1 hκ0 hκ1 (fun _ => g) s g hs).eventually
      (gt_mem_nhds hθ)

/-! ## The rule godelclaw's goal kernel runs -/

/-- Scaling to a budget `B`: when the total STI is over a positive budget, every goal is
multiplied by `B / total`; otherwise nothing changes. -/
noncomputable def budgetFactor [Fintype ι] (B : ℝ) (s : ι → ℝ) : ℝ :=
  if 0 < B ∧ B < ∑ x, s x then B / ∑ x, s x else 1

theorem budgetFactor_pos [Fintype ι] (B : ℝ) (s : ι → ℝ) : 0 < budgetFactor B s := by
  unfold budgetFactor
  split_ifs with h
  · exact div_pos h.1 (h.1.trans h.2)
  · exact one_pos

theorem budgetFactor_le_one [Fintype ι] (B : ℝ) (s : ι → ℝ) : budgetFactor B s ≤ 1 := by
  unfold budgetFactor
  split_ifs with h
  · rw [div_le_one (h.1.trans h.2)]
    exact h.2.le
  · exact le_rfl

/-- The goal kernel's rule at each wake: decay by `19/20`, then scale to the budget. -/
noncomputable def godelclawStep [Fintype ι] (B : ℝ) : Step ι :=
  blindStep (19 / 20) (budgetFactor B)

theorem godelclaw_work_independent [Fintype ι] (B : ℝ) (w w' : ℕ → ι) (n : ℕ)
    (s : ι → ℝ) : run (godelclawStep B) w n s = run (godelclawStep B) w' n s :=
  blind_run_work_independent _ _ w w' n s

theorem godelclaw_order [Fintype ι] (B : ℝ) (w : ℕ → ι) (s : ι → ℝ) {g h : ι}
    (hgh : s g < s h) (n : ℕ) : run (godelclawStep B) w n s g < run (godelclawStep B) w n s h :=
  blind_run_order _ _ (by norm_num) (budgetFactor_pos B) w s hgh n

/-- Under godelclaw's rule, a goal worked on at every wake falls below the cull threshold
`1/20` and stays there. -/
theorem godelclaw_worked_goal_falls_below_cull [Fintype ι] (B : ℝ) (s : ι → ℝ) (g : ι)
    (hs : 0 ≤ s g) : ∃ N, ∀ n ≥ N, run (godelclawStep B) (fun _ => g) n s g < 1 / 20 :=
  blind_worked_goal_falls_below _ _ (by norm_num) (by norm_num)
    (fun s => (budgetFactor_pos B s).le) (budgetFactor_le_one B) s g hs (by norm_num)

/-! ## The repaired rule: work stimulates the goal it serves -/

variable [DecidableEq ι]

/-- The same decay and scaling, then the goal worked on gets `σ` more, capped at `1`. -/
def focusStep (d σ : ℝ) (κ : (ι → ℝ) → ℝ) : Step ι :=
  fun w s g => if g = w then min 1 (blindStep d κ w s g + σ) else blindStep d κ w s g

/-- The goal just worked on has STI at least `min 1 σ`. -/
theorem focus_floor (d σ : ℝ) (κ : (ι → ℝ) → ℝ) (hd : 0 ≤ d) (hκ0 : ∀ s, 0 ≤ κ s)
    (w : ι) (s : ι → ℝ) (hs : 0 ≤ s w) : min 1 σ ≤ focusStep d σ κ w s w := by
  have hb : 0 ≤ blindStep d κ w s w := mul_nonneg (hκ0 _) (mul_nonneg hd hs)
  simp only [focusStep]
  exact min_le_min_left 1 (by linarith)

/-- A goal that is not worked on still decays. -/
theorem focus_idle (d σ : ℝ) (κ : (ι → ℝ) → ℝ) (hd : 0 ≤ d) (hκ0 : ∀ s, 0 ≤ κ s)
    (hκ1 : ∀ s, κ s ≤ 1) (w : ι) (s : ι → ℝ) {g : ι} (hg : g ≠ w) (hs : 0 ≤ s g) :
    0 ≤ focusStep d σ κ w s g ∧ focusStep d σ κ w s g ≤ d * s g := by
  have hds : 0 ≤ d * s g := mul_nonneg hd hs
  simp only [focusStep, hg, blindStep]
  refine ⟨mul_nonneg (hκ0 _) hds, ?_⟩
  calc κ _ * (d * s g) ≤ 1 * (d * s g) := mul_le_mul_of_nonneg_right (hκ1 _) hds
    _ = d * s g := one_mul _

/-- A goal worked on at every wake eventually ranks above every goal never worked on. -/
theorem focus_run_overtakes (d σ : ℝ) (κ : (ι → ℝ) → ℝ) (hd0 : 0 ≤ d) (hd1 : d < 1)
    (hσ : 0 < σ) (hκ0 : ∀ s, 0 ≤ κ s) (hκ1 : ∀ s, κ s ≤ 1) (s : ι → ℝ)
    (hs0 : ∀ x, 0 ≤ s x) (hs1 : ∀ x, s x ≤ 1) {g h : ι} (hhg : h ≠ g) :
    ∃ N, ∀ n ≥ N,
      run (focusStep d σ κ) (fun _ => g) n s h < run (focusStep d σ κ) (fun _ => g) n s g := by
  set m := min 1 σ with hm
  have hm0 : 0 < m := lt_min one_pos hσ
  -- The worked goal stays nonnegative, and is at least `m` after its first wake.
  have hg0 : ∀ n, 0 ≤ run (focusStep d σ κ) (fun _ => g) n s g := by
    intro n
    induction n with
    | zero => exact hs0 g
    | succ n ih =>
      exact hm0.le.trans (focus_floor d σ κ hd0 hκ0 g _ ih)
  have hgm : ∀ n, m ≤ run (focusStep d σ κ) (fun _ => g) (n + 1) s g := fun n =>
    focus_floor d σ κ hd0 hκ0 g _ (hg0 n)
  -- The idle goal is bounded by `d ^ n * s h`.
  have hh : ∀ n, 0 ≤ run (focusStep d σ κ) (fun _ => g) n s h ∧
      run (focusStep d σ κ) (fun _ => g) n s h ≤ d ^ n * s h := by
    intro n
    induction n with
    | zero => simpa using hs0 h
    | succ n ih =>
      obtain ⟨i0, i1⟩ := ih
      obtain ⟨j0, j1⟩ := focus_idle d σ κ hd0 hκ0 hκ1 g
        (run (focusStep d σ κ) (fun _ => g) n s) hhg i0
      refine ⟨j0, j1.trans ?_⟩
      calc d * run (focusStep d σ κ) (fun _ => g) n s h ≤ d * (d ^ n * s h) :=
            mul_le_mul_of_nonneg_left i1 hd0
        _ = d ^ (n + 1) * s h := by ring
  obtain ⟨N0, hN0⟩ := eventually_atTop.1 <|
    (tendsto_pow_atTop_nhds_zero_of_lt_one hd0 hd1).eventually (gt_mem_nhds hm0)
  refine ⟨max N0 1, fun n hn => ?_⟩
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  have hpow : d ^ (k + 1) < m := hN0 _ (le_trans (le_max_left _ _) hn)
  calc run (focusStep d σ κ) (fun _ => g) (k + 1) s h ≤ d ^ (k + 1) * s h := (hh _).2
    _ ≤ d ^ (k + 1) * 1 := mul_le_mul_of_nonneg_left (hs1 h) (pow_nonneg hd0 _)
    _ = d ^ (k + 1) := mul_one _
    _ < m := hpow
    _ ≤ run (focusStep d σ κ) (fun _ => g) (k + 1) s g := hgm k

/-- Different work leaves different attention: from no attention at all, one wake on `g`
gives `g` a positive STI, while one wake on another goal leaves it at zero. -/
theorem focus_informative (d σ : ℝ) (κ : (ι → ℝ) → ℝ) (hσ : 0 < σ) {g h : ι} (hgh : g ≠ h) :
    run (focusStep d σ κ) (fun _ => g) 1 0 g ≠ run (focusStep d σ κ) (fun _ => h) 1 0 g := by
  have hm0 : 0 < min 1 σ := lt_min one_pos hσ
  simp only [run_succ, run_zero, focusStep, blindStep, hgh, Pi.zero_apply, mul_zero, zero_add]
  exact hm0.ne'

end Mettapedia.CognitiveArchitecture.GoalAttention
