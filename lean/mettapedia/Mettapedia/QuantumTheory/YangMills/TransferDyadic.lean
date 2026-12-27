import Mettapedia.QuantumTheory.YangMills.TransferRankLimit

/-!
# A common limit on three dyadic shapes suffices for a band gap

The measured lengths are a geometric sequence. On the spatial cube of
twice the measured side they supply heat moments at durations in the
ratio one, two and four. The excess of the largest weight above one
then tends to zero. A rectangular comparison fills the intervals
between measurements before the uniform spectral estimate is invoked.
-/

set_option autoImplicit false
noncomputable section
open Real Set Filter Topology

namespace Mettapedia.QuantumTheory.YangMills.TransferDefect.Band

variable {ι : Type*} {Z : Boxes} {E : Energy ι}

namespace Law

variable (h : Law Z E) {x : ℝ}
include h

theorem dyadic_ground (hx : 0 < x) {a : ℝ} (ha : 0 < a)
    (hc : 2*Z x (2*x) (2*x) (2*x) - 3*diagonal Z (2*x) +
      Z (4*x) (2*x) (2*x) (2*x) ≤ a^2) :
    Ground E (2*x) (2*a/(2*x)^4) := by
  have hx' : 0 < 2*x := by positivity
  let w i := exp (-x * E (2*x) (2*x) (2*x) i)
  have hc' : HasSum (fun i => cost (w i))
      (2*Z x (2*x) (2*x) (2*x) - 3*diagonal Z (2*x) + Z (4*x) (2*x) (2*x) (2*x)) := by
    refine moment_cost (h.cut _ _ _ _ hx hx' hx' hx') ?_ ?_
    · refine (h.cut _ _ _ _ hx' hx' hx' hx').congr_fun fun i => ?_
      rw [← exp_nat_mul]
      push_cast
      congr 1
      ring
    · refine (h.cut _ _ _ _ (by positivity : 0 < 4*x) hx' hx' hx').congr_fun fun i => ?_
      rw [← exp_nat_mul]
      push_cast
      congr 1
      ring
  refine h.rectangular hx' fun i => ?_
  have hi := ((hc'.summable.le_tsum i (fun _ _ => cost_nonneg (exp_pos _).le)).trans_eq
    hc'.tsum_eq).trans hc
  have hw : w i ≤ 1+a := by
    by_cases hw : 1/2 ≤ w i
    · nlinarith only [(high hw).1.trans hi, ha]
    · linarith
  apply le_of_mul_le_mul_left _ hx
  rw [show x*((2*x)^3*(2*a/(2*x)^4)) = a by field_simp]
  linarith only [hw, show -x * E (2*x) (2*x) (2*x) i + 1 ≤ w i from add_one_le_exp _]

private lemma dyadic_fill (hx : 0 < x) {a t : ℝ} (ha : 0 < a)
    (hg : Ground E x (2*a/x^4)) (ht : x ≤ t) (ht' : t ≤ 2*x) :
    Z (4*t) t t t - diagonal Z t ≤
      exp (log (diagonal Z x) + 128*a) - exp (log (diagonal Z (2*x)) - 32*a) := by
  have ht0 := hx.trans_le ht
  have hu := h.compare hx hg le_rfl le_rfl le_rfl le_rfl (by linarith : x ≤ 4*t) ht ht ht
  have hl := h.compare hx hg ht ht ht ht ht' ht' ht' ht'
  have hg' : 0 ≤ 2*a/x^4 := by positivity
  have hu' := mul_le_mul_of_nonneg_right
    (show 4*t*t*t*t - x*x*x*x ≤ 4*(2*x)*(2*x)*(2*x)*(2*x) by
      apply sub_le_self _ (by positivity) |>.trans
      gcongr) hg'
  have hl' := mul_le_mul_of_nonneg_right
    (sub_le_self ((2*x)*(2*x)*(2*x)*(2*x)) (by positivity : 0 ≤ t*t*t*t)) hg'
  rw [show 4*(2*x)*(2*x)*(2*x)*(2*x)*(2*a/x^4) = 128*a by field_simp; ring] at hu'
  rw [show (2*x)*(2*x)*(2*x)*(2*x)*(2*a/x^4) = 32*a by field_simp; ring] at hl'
  apply sub_le_sub
  · rw [← log_le_iff_le_exp (h.pos (by positivity) ht0 ht0 ht0)]
    unfold diagonal
    linarith only [hu, hu']
  · unfold diagonal
    rw [← le_log_iff_exp_le (h.pos ht0 ht0 ht0 ht0)]
    linarith only [hl, hl']

omit h in
private lemma dyadic_interval (hx : 0 < x) {P : ℝ → Prop}
    (hu : ∀ᶠ n : ℕ in atTop, ∀ t : ℝ, 2^n*x ≤ t → t ≤ 2*(2^n*x) → P t) :
    ∀ᶠ t : ℝ in atTop, P t := by
  obtain ⟨k,hk⟩ := eventually_atTop.1 hu
  filter_upwards [eventually_ge_atTop (2^k*x)] with t ht
  have hb := (le_div_iff₀ hx).mpr ht
  obtain ⟨n,hn,hn'⟩ := exists_nat_pow_near ((one_le_pow₀ (by norm_num)).trans hb)
    (by norm_num : (1:ℝ) < 2)
  have he : k ≤ n := by
    by_contra! hlt
    exact (not_le.mpr hn') ((pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hlt).trans hb)
  refine hk n he t ((le_div_iff₀ hx).mp hn) ?_
  rw [pow_succ'] at hn'
  rw [← mul_assoc, ← div_le_iff₀ hx]
  exact hn'.le


/-- Three sequences of measurements, with no specified rate of convergence,
give constants uniform over all sufficiently large real spatial sides. -/
theorem dyadic_gap {B : ℝ} (hx : 0 < x)
    (h₀ : Tendsto (fun n : ℕ => log (diagonal Z (2^n*x))) atTop (𝓝 B))
    (h₁ : Tendsto (fun n : ℕ => let t := 2^n*x; log (Z (2*t) t t t)) atTop (𝓝 B))
    (h₃ : Tendsto (fun n : ℕ => let t := 2^n*x; log (Z t (2*t) (2*t) (2*t))) atTop (𝓝 B)) :
    ∃ (N : ℕ) (s : ℝ), 0 < N ∧ 0 < s ∧
      ∀ t, s ≤ t → ∃ D : Set ι, D.Finite ∧ D.ncard = N ∧
        (∀ i ∈ D, (t * E t t t i)^2 ≤ exp (-(log 2 / (2*s))*t)) ∧
        (∀ i ∉ D, log 2 / (2*s) ≤ E t t t i) := by
  suffices hh : ∀ ε : ℝ, 0 < ε → ∀ᶠ t in atTop, Z (4*t) t t t - diagonal Z t ≤ ε by
    obtain ⟨N,s,hN,hs,hu⟩ := h.enter_fourth hh
    refine ⟨N,s,hN,hs,?_⟩
    intro t ht
    have ht' := hs.trans_le ht
    exact spectral_gap h.spectral hs hu ht (E t t t)
      (fun _ _ => h.cut _ _ _ _ (by positivity) ht' ht' ht')
  have hp (n : ℕ) : 0 < 2^n*x := by positivity
  have hp' (n : ℕ) : 0 < 2*(2^n*x) := by positivity
  have hs₀ : Tendsto (fun n : ℕ => log (diagonal Z (2*(2^n*x)))) atTop (𝓝 B) := by
    simpa [Function.comp_def, pow_succ', mul_assoc] using h₀.comp (tendsto_add_atTop_nat 1)
  have hs₁ : Tendsto (fun n : ℕ => let t := 2*(2^n*x); log (Z (2*t) t t t)) atTop (𝓝 B) := by
    simpa [Function.comp_def, pow_succ', mul_assoc] using h₁.comp (tendsto_add_atTop_nat 1)
  have hr := ((h₃.rexp.const_mul 2).sub (hs₀.rexp.const_mul 3)).add hs₁.rexp
  rw [show 2*exp B - 3*exp B + exp B = 0 by ring] at hr
  intro ε hε
  have hu : ∀ᶠ a : ℝ in 𝓝[>] 0, exp (B+128*a) - exp (B-32*a) < ε := by
    have hcont : Continuous (fun a : ℝ => exp (B+128*a) - exp (B-32*a)) := by fun_prop
    exact (hcont.continuousWithinAt (x := 0)).eventually (gt_mem_nhds (by simpa using hε))
  have ha0 : ∀ᶠ a : ℝ in 𝓝[>] 0, 0 < a := self_mem_nhdsWithin
  obtain ⟨a,ha,ha'⟩ := (ha0.and hu).exists
  change 0 < a at ha
  have hlim := ((hs₀.add_const (128*a)).rexp).sub
    (((hs₀.comp (tendsto_add_atTop_nat 1)).sub_const (32*a)).rexp)
  apply dyadic_interval (show 0 < 2*x by positivity)
  filter_upwards [hr.eventually (gt_mem_nhds (sq_pos_of_pos ha)),
    hlim.eventually (gt_mem_nhds ha')] with n hn hm
  dsimp only [Function.comp_def] at hn hm
  rw [exp_log (h.pos (hp n) (hp' n) (hp' n) (hp' n)),
    exp_log (zero_lt_one.trans_le (h.one (hp' n))),
    exp_log (h.pos (by positivity : 0 < 2*(2*(2^n*x))) (hp' n) (hp' n) (hp' n)),
    show 2*(2*(2^n*x)) = 4*(2^n*x) by ring] at hn
  rw [pow_succ', mul_assoc (2:ℝ) (2^n) x] at hm
  rw [show 2^n*(2*x)=2*(2^n*x) by ring]
  intro t ht ht'
  exact (h.dyadic_fill (hp' n) ha (h.dyadic_ground (hp n) ha hn.le) ht ht').trans hm.le

end Law
end Mettapedia.QuantumTheory.YangMills.TransferDefect.Band
