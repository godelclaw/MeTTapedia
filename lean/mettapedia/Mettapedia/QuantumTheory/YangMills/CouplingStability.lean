import Mettapedia.QuantumTheory.YangMills.CouplingScale
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Stability along a decreasing inverse-temperature schedule

A neutral coordinate is centered by its known transient drift.
Its one-step error includes feedback from a contracting coordinate,
whose forcing decays only like the reciprocal temperature parameter.
We prove a first-exit estimate for this pair. One-step control is
needed only inside the indicated bounds. Both the transient forcing
and an error of order B^(-1-σ) are allowed. The total error in the
neutral coordinate goes to zero at a large terminal parameter,
independently of how far above it the evolution starts.
-/

set_option autoImplicit false

noncomputable section

namespace Mettapedia.QuantumTheory.YangMills.CouplingDrift

open Finset Real Filter

variable {a σ q ρ D P F G K L : ℝ} {B U : ℕ → ℝ} {n : ℕ}

/-- An envelope for the accumulated error at terminal parameter x. -/
def terminalError (a σ ρ D P K L x : ℝ) : ℝ :=
  L * ((D + 1) / (1 - ρ) / x + P * (1 / x / a)) + K * (1 / x ^ σ / (σ * a))

theorem terminalError_mono {x y : ℝ} (ha : 0 < a) (hs : 0 < σ) (hr : ρ < 1)
    (hD : 0 ≤ D) (hP : 0 ≤ P) (hK : 0 ≤ K) (hL : 0 ≤ L)
    (hx : 0 < x) (hxy : x ≤ y) :
    terminalError a σ ρ D P K L y ≤ terminalError a σ ρ D P K L x := by
  unfold terminalError
  have ht := sub_pos.mpr hr
  gcongr

private theorem floor_le (ha : 0 < a) (h : ∀ i < n, a ≤ B i - B (i+1))
    (i : ℕ) (hi : i ≤ n) : B n ≤ B i := by
  induction n, hi using Nat.le_induction with
  | base => exact le_rfl
  | succ j _ ih =>
    exact le_trans (by linarith [h j (Nat.lt_succ_self j)] : B (j+1) ≤ B j)
      (ih fun l hl => h l (Nat.lt_succ_of_lt hl))

theorem stable_step (hq : 0 ≤ q) (hr : 0 ≤ ρ) (hP : 0 ≤ P)
    (hF : F ≤ (ρ - q) * D) (hG : G ≤ (1 - q) * P)
    (hb : 0 < B (n+1)) (h : B (n+1) ≤ B n) (hu : U n ≤ D * ρ ^ n + P / B n)
    (hc : U (n+1) ≤ q * U n + F * ρ ^ n + G / B n) :
    U (n+1) ≤ D * ρ ^ (n+1) + P / B (n+1) := by
  have hb' := hb.trans_le h
  have ht := div_le_div_of_nonneg_left hP hb h
  rw [pow_succ]
  have hgu := div_le_div_of_nonneg_right hG hb'.le
  have hh := mul_le_mul_of_nonneg_left hu hq
  simp only [div_eq_mul_inv] at hgu ht hh hc ⊢
  linarith only [hc, ht, hh, mul_le_mul_of_nonneg_right hF (pow_nonneg hr n), hgu]

variable {E : Type*} [NormedAddCommGroup E] {z : ℕ → E}

/-- The feedback sum costs O(1/B n) even if the neutral error
is controlled at a larger order O((B n)^(-σ)). -/
theorem neutral_error (ha : 0 < a) (hs : 0 < σ) (hr : 0 ≤ ρ) (hr' : ρ < 1)
    (hD : 0 ≤ D) (hP : 0 ≤ P) (hK : 0 ≤ K) (hL : 0 ≤ L)
    (hb : 0 < B n) (h : ∀ i < n, a ≤ B i - B (i+1))
    (hu : ∀ i < n, U i ≤ D * ρ ^ i + P / B i)
    (hz : ∀ i < n, ‖z (i+1) - z i‖ ≤ L * ((U i + ρ ^ i) / B i) +
      K * (1 / (B i * B i ^ σ))) :
    ‖z n - z 0‖ ≤ terminalError a σ ρ D P K L (B n) := by
  have hp (i) (hi : i ≤ n) := hb.trans_le (floor_le ha h i hi)
  have he (i) (hi : i < n) :
      (U i + ρ ^ i) / B i ≤
        (D + 1) * ρ ^ i / B n + P * (1 / (B i * B i)) := by
    calc
      _ ≤ (D * ρ ^ i + P / B i + ρ ^ i) / B i :=
        div_le_div_of_nonneg_right (by gcongr; exact hu i hi) (hp i hi.le).le
      _ = (D + 1) * ρ ^ i / B i + P * (1 / (B i * B i)) := by ring
      _ ≤ _ := by
        exact add_le_add_left (div_le_div_of_nonneg_left (by positivity) hb
          (floor_le ha h i hi.le)) _
  have hg : ∑ i ∈ range n, ρ ^ i ≤ 1 / (1 - ρ) := by
    rw [le_div_iff₀ (sub_pos.mpr hr')]
    linarith [geom_sum_mul ρ n, pow_nonneg hr n]
  unfold terminalError
  calc
    _ = ‖∑ i ∈ range n, (z (i+1) - z i)‖ := by rw [sum_range_sub]
    _ ≤ ∑ i ∈ range n, ‖z (i+1) - z i‖ := norm_sum_le _ _
    _ ≤ ∑ i ∈ range n, (L * ((D + 1) * ρ ^ i / B n + P * (1 / (B i * B i))) +
        K * (1 / (B i * B i ^ σ))) := by
      exact sum_le_sum fun i hi => (hz i (mem_range.mp hi)).trans
        (add_le_add_left (mul_le_mul_of_nonneg_left (he i (mem_range.mp hi)) hL) _)
    _ ≤ _ := by
      rw [sum_add_distrib, ← mul_sum, ← mul_sum, sum_add_distrib]
      simp_rw [div_eq_mul_inv _ (B n)]
      rw [← sum_mul, ← div_eq_mul_inv, ← mul_sum, ← mul_sum, ← div_eq_mul_inv]
      have hgeo : (D+1) * (∑ i ∈ range n, ρ ^ i) ≤ (D+1) / (1-ρ) := by
        simpa [div_eq_mul_inv] using mul_le_mul_of_nonneg_left hg
          (show 0 ≤ D+1 by positivity)
      exact add_le_add (mul_le_mul_of_nonneg_left
        (add_le_add (div_le_div_of_nonneg_right hgeo hb.le)
          (mul_le_mul_of_nonneg_left (square_sum ha hp h) hP)) hL)
        (mul_le_mul_of_nonneg_left (power_sum ha hs hp h) hK)

/-- Simultaneous induction. The predicate carries any other estimates
needed by the single-step theorem. Bounds for the next step are required
only as long as all of the current estimates hold. -/
theorem stay_in_window {R : ℕ → Prop}
    (ha : 0 < a) (hs : 0 < σ) (hr : 0 ≤ ρ) (hr' : ρ < 1)
    (hD : 0 ≤ D) (hP : 0 ≤ P) (hK : 0 ≤ K) (hL : 0 ≤ L)
    (hq : 0 ≤ q) (hF : F ≤ (ρ - q) * D) (hG : G ≤ (1 - q) * P)
    (hb : 0 < B n) (h : ∀ i < n, a ≤ B i - B (i+1))
    (hsmall : terminalError a σ ρ D P K L (B n) ≤ 1)
    (hinit : R 0) (hU : U 0 ≤ D)
    (step : ∀ i < n, R i → ‖z i - z 0‖ ≤ 1 → U i ≤ D + P / B n →
      R (i+1) ∧ U (i+1) ≤ q * U i + F * ρ ^ i + G / B i ∧
      ‖z (i+1) - z i‖ ≤
        L * ((U i + ρ ^ i) / B i) + K * (1 / (B i * B i ^ σ))) :
    ∀ i ≤ n, R i ∧ U i ≤ D * ρ ^ i + P / B i ∧
      ‖z i - z 0‖ ≤ terminalError a σ ρ D P K L (B i) := by
  have hp (i) (hi : i ≤ n) := hb.trans_le (floor_le ha h i hi)
  have gen (i) (hi : i < n) (hR : R i) (hu : U i ≤ D * ρ ^ i + P / B i)
      (hz : ‖z i - z 0‖ ≤ terminalError a σ ρ D P K L (B i)) :=
    step i hi hR (hz.trans ((terminalError_mono ha hs hr' hD hP hK hL hb
      (floor_le ha h i hi.le)).trans hsmall))
      (hu.trans (add_le_add (mul_le_of_le_one_right hD (pow_le_one₀ hr hr'.le))
        (div_le_div_of_nonneg_left hP hb (floor_le ha h i hi.le))))
  intro i
  induction i using Nat.strong_induction_on with
  | h i ih =>
    intro hi
    have hu (j : ℕ) (hj : j < i) := (ih j hj (hj.le.trans hi)).2.1
    have hstep (j : ℕ) (hj : j < i) :=
      let t := ih j hj (hj.le.trans hi)
      gen j (hj.trans_le hi) t.1 t.2.1 t.2.2
    have hz := neutral_error ha hs hr hr' hD hP hK hL (hp i hi)
      (fun j hj => h j (hj.trans_le hi)) hu (fun j hj => (hstep j hj).2.2)
    refine ⟨?_, ?_, hz⟩
    · cases i with
      | zero => exact hinit
      | succ j => exact (hstep j (by omega)).1
    · cases i with
      | zero =>
        rw [pow_zero, mul_one]
        exact hU.trans (le_add_of_nonneg_right (div_nonneg hP (hp 0 hi).le))
      | succ j =>
        exact stable_step hq hr hP hF hG (hp (j+1) hi) (by linarith [h j hi])
          (hu j (by omega)) (hstep j (by omega)).2.1

/-- The terminal parameter can be chosen before the number of steps. -/
theorem terminalError_small (a ρ D P K L : ℝ) (hs : 0 < σ) {ε : ℝ} (he : 0 < ε) :
    ∃ x₀ : ℝ, 0 < x₀ ∧ ∀ x ≥ x₀, terminalError a σ ρ D P K L x ≤ ε := by

  have ht : Tendsto (terminalError a σ ρ D P K L) atTop (nhds 0) := by
    change Tendsto (fun x : ℝ => terminalError a σ ρ D P K L x) atTop (nhds 0)
    have h₁ := tendsto_const_nhds (x := (D + 1) / (1 - ρ)) |>.div_atTop tendsto_id
    have h₂ := tendsto_const_nhds (x := (1 : ℝ)) |>.div_atTop (tendsto_id (α := ℝ))
    have h₃ := tendsto_const_nhds (x := (1 : ℝ)) |>.div_atTop (tendsto_rpow_atTop hs)
    simpa [terminalError] using ((h₁.add ((h₂.div_const a).const_mul P)).const_mul L).add
      ((h₃.div_const (σ * a)).const_mul K)
  obtain ⟨x₀, h⟩ := Filter.eventually_atTop.1 ((Filter.eventually_gt_atTop (0 : ℝ)).and
    (ht.eventually (gt_mem_nhds he)))
  exact ⟨x₀, (h x₀ le_rfl).1, fun x hx => (h x hx).2.le⟩

/-- Cost of a string of exceptional contributions. A string of H
uninterrupted inherited steps gains a factor of four. Before then only
a rough single-step growth bound is available. The remaining terms
start at a new event or an interaction between existing events. -/
def windowCost (H : ℕ) (C ε : ℝ) (X δ : ℕ → ℝ) (i : ℕ) : ℝ :=
  (if i < H then C ^ i * X 0 else X (i-H) / 4) +
    ∑ j ∈ range (min H i), C ^ j * (ε * X (i-1-j) + δ (i-1-j))

variable {H : ℕ} {C ε c : ℝ} {X δ W : ℕ → ℝ}

theorem window_le (hH : 0 < H) (hC : 0 ≤ C) (hε : 0 ≤ ε) (hc : 0 ≤ c)
    (hw : ∀ i ≤ n, 0 ≤ W i) (hm : ∀ i j, i ≤ j → j ≤ n → W i ≤ W j)
    (hinit : ∀ j < H, C ^ j * X 0 ≤ W 0 / 2)
    (hbudget : (∑ j ∈ range H, C ^ j) * (ε + c) ≤ 1 / 2)
    (hn : 0 < n) (he : ∀ i < n, δ i ≤ c * W i) (hx : ∀ i < n, X i ≤ W i) :
    windowCost H C ε X δ n ≤ W n := by
  have hw' := hw n le_rfl
  have hh : (if n < H then C ^ n * X 0 else X (n-H) / 4) ≤ W n / 2 := by
    split
    · exact (hinit _ ‹_›).trans (by gcongr; exact hm 0 n (Nat.zero_le n) le_rfl)
    · linarith [hx (n-H) (by omega), hm (n-H) n (by omega) le_rfl]
  have hsum : ∑ j ∈ range (min H n), C ^ j * (ε * X (n-1-j) + δ (n-1-j)) ≤ W n / 2 := by
    calc
      _ ≤ ∑ j ∈ range (min H n), C ^ j * ((ε+c) * W n) := by
        apply sum_le_sum
        intro j hj
        have hji : n-1-j < n := by omega
        have hm' := hm (n-1-j) n hji.le le_rfl
        apply mul_le_mul_of_nonneg_left _ (pow_nonneg hC j)
        rw [add_mul]
        exact add_le_add (mul_le_mul_of_nonneg_left ((hx _ hji).trans hm') hε)
          ((he _ hji).trans (mul_le_mul_of_nonneg_left hm' hc))
      _ ≤ (∑ j ∈ range H, C ^ j) * ((ε+c) * W n) := by
        rw [← sum_mul]
        exact mul_le_mul_of_nonneg_right
          (sum_le_sum_of_subset_of_nonneg (range_mono (min_le_left H n))
            (fun j _ _ => pow_nonneg hC j)) (by positivity)
      _ ≤ _ := by linarith only [mul_le_mul_of_nonneg_right hbudget hw']
  unfold windowCost
  linarith only [hh, hsum]

/-- Simultaneous induction for a neutral drift, a stable deviation,
a nonlinear regular remainder and exceptional activities. The input
provides local estimates whenever the preceding states are admissible.
In particular the activity inequality can use the entire last H steps.
No bound on the number of steps occurs in the smallness tests. -/
theorem coupled_window {Y V : ℕ → ℝ} {u v w : ℝ} {Good : ℕ → Prop}
    (ha : 0 < a) (hs : 0 < σ) (hr : 0 ≤ ρ) (hr' : ρ < 1)
    (hD : 0 ≤ D) (hP : 0 ≤ P) (hK : 0 ≤ K) (hL : 0 ≤ L)
    (hq : 0 ≤ q) (hF : F ≤ (ρ - q) * D) (hG : G ≤ (1 - q) * P)
    (hb : 0 < B n) (h : ∀ i < n, a ≤ B i - B (i+1))
    (hsmall : terminalError a σ ρ D P K L (B n) ≤ 1)
    (hH : 0 < H) (hC : 0 ≤ C) (hε : 0 ≤ ε) (hc : 0 ≤ c)
    (hw : ∀ i ≤ n, 0 ≤ W i) (hm : ∀ i j, i ≤ j → j ≤ n → W i ≤ W j)
    (hinit : ∀ j < H, C ^ j * X 0 ≤ W 0 / 2)
    (hbudget : (∑ j ∈ range H, C ^ j) * (ε + c) ≤ 1 / 2)
    (he : ∀ i < n, δ i ≤ c * W i)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hY : ∀ i < n, 0 ≤ Y i)
    (hreg : ∀ i < n, (u + v * V i + w) * V i ≤ V (i+1))
    (hgood : Good 0) (hU : U 0 ≤ D) (hY₀ : Y 0 ≤ V 0)
    (step : ∀ i < n, (∀ j ≤ i, Good j ∧ Y j ≤ V j ∧ X j ≤ W j) →
      ‖z i - z 0‖ ≤ 1 → U i ≤ D + P / B n →
      Good (i+1) ∧ U (i+1) ≤ q * U i + F * ρ ^ i + G / B i ∧
      ‖z (i+1) - z i‖ ≤ L * ((U i + ρ ^ i) / B i) + K * (1 / (B i * B i ^ σ)) ∧
      Y (i+1) ≤ u * Y i + v * (Y i)^2 + w * V i ∧
      X (i+1) ≤ windowCost H C ε X δ (i+1)) :
    ∀ i ≤ n, Good i ∧ U i ≤ D * ρ ^ i + P / B i ∧
      ‖z i - z 0‖ ≤ terminalError a σ ρ D P K L (B i) ∧
      Y i ≤ V i ∧ X i ≤ W i := by
  let R (i : ℕ) := ∀ j ≤ i, Good j ∧ Y j ≤ V j ∧ X j ≤ W j
  have h₀ : R 0 := by
    intro j hj
    have := hinit 0 hH
    simp only [pow_zero, one_mul] at this
    obtain rfl : j = 0 := by omega
    exact ⟨hgood, hY₀, by linarith [hw 0 (Nat.zero_le n)]⟩
  have hnext (i : ℕ) (hi : i < n) (hiR : R i) (hz : ‖z i - z 0‖ ≤ 1)
      (hUi : U i ≤ D + P / B n) :
      R (i+1) ∧ U (i+1) ≤ q * U i + F * ρ ^ i + G / B i ∧
        ‖z (i+1) - z i‖ ≤ L * ((U i + ρ ^ i) / B i) + K * (1 / (B i * B i ^ σ)) := by
    obtain ⟨hgi, hui, hzi, hyi, hxi⟩ := step i hi hiR hz hUi
    refine ⟨?_, hui, hzi⟩
    intro j hj
    rcases Nat.eq_or_lt_of_le hj with rfl | hj'
    · refine ⟨hgi, hyi.trans ?_, hxi.trans ?_⟩
      · have hy := (hiR i le_rfl).2.1
        have hsq := pow_le_pow_left₀ (hY i hi) hy 2
        linarith only [mul_le_mul_of_nonneg_left hsq hv, mul_le_mul_of_nonneg_left hy hu,
          hreg i hi]
      · exact window_le hH hC hε hc (fun j hj => hw j (hj.trans hi))
          (fun j j' hj hj' => hm j j' hj (hj'.trans hi)) hinit hbudget
          (Nat.succ_pos i) (fun j hj => he j (hj.trans_le hi))
          (fun j hj => (hiR j (Nat.le_of_lt_succ hj)).2.2)
    · exact hiR _ (Nat.le_of_lt_succ hj')
  intro i hi
  obtain ⟨hiR, hiU, hiz⟩ :=
    stay_in_window ha hs hr hr' hD hP hK hL hq hF hG hb h hsmall h₀ hU hnext i hi
  exact ⟨(hiR i le_rfl).1, hiU, hiz, (hiR i le_rfl).2⟩

end Mettapedia.QuantumTheory.YangMills.CouplingDrift
