import Mettapedia.QuantumTheory.YangMills.TransferBoost
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-!
# Convexity in the square of the temperature

Keep the two spectator periods fixed. On one spatial section the trace
has a convex perspective. In the exchanged section, the relative energy
bound suppresses the entire contribution to the limit from excited
states. The spatial period and the boost grow in a single limit.
-/

set_option autoImplicit false
noncomputable section
open Real Set Filter Topology

namespace Mettapedia.QuantumTheory.YangMills.TransferDefect.Momentum

variable {ι : Type*}

private lemma trace_pos [Nonempty ι] {a : ι → ℝ} {M : ℝ}
    (h : HasSum (fun i => exp (a i)) M) :
    0 < M := by
  obtain ⟨i⟩ := ‹Nonempty ι›
  rw [← h.tsum_eq]
  exact lt_of_lt_of_le (exp_pos _) (h.summable.le_tsum i (fun _ _ => (exp_pos _).le))

lemma trace_mix [Nonempty ι] {a b : ι → ℝ} {p q A B C : ℝ}
    (ha : HasSum (fun i => exp (a i)) A)
    (hb : HasSum (fun i => exp (b i)) B)
    (hc : HasSum (fun i => exp (p*a i + q*b i)) C)
    (hp : 0 ≤ p) (hq : 0 ≤ q) (hs : p+q=1) :
    log C ≤ p*log A + q*log B := by
  have hA := trace_pos ha
  have hB := trace_pos hb
  have hC := trace_pos hc
  rw [log_le_iff_le_exp hC, ← div_le_one (exp_pos _), ← hs]
  have h₁ := (ha.div_const A).mul_left p
  have h₂ := (hb.div_const B).mul_left q
  rw [div_self hA.ne', mul_one] at h₁
  rw [div_self hB.ne', mul_one] at h₂
  refine hasSum_le ?_ (hc.div_const _) (h₁.add h₂)
  intro i
  have he := convexOn_exp.2 (mem_univ (a i-log A)) (mem_univ (b i-log B)) hp hq hs
  rw [← exp_sub]
  simp only [smul_eq_mul,exp_sub,exp_log hA,exp_log hB] at he
  convert! he using 2
  ring

lemma trace_perspective [Nonempty ι] {M : ℝ → ℝ} (a b : ι → ℝ)
    (h : ∀ z, 0 < z → HasSum (fun i => exp (a i / z + b i)) (M z)) :
    ConvexOn ℝ (Ioi 0) (fun z => z * log (M z)) := by
  refine ⟨convex_Ioi _, ?_⟩
  intro x hx y hy s t hs ht hst
  have hz : 0 < s*x+t*y := (convex_Ioi (𝕜 := ℝ) 0) hx hy hs ht hst
  change 0 < x at hx
  change 0 < y at hy
  let z := s*x+t*y
  change 0 < z at hz
  have h0 : s*x/z + t*y/z = 1 := by rw [← add_div, div_self hz.ne']
  have hm := trace_mix (h x hx) (h y hy) (C := M z)
    (p := s*x/z) (q := t*y/z) (by
      refine (h _ hz).congr_fun fun i => ?_
      congr 1
      rw [mul_add,mul_add,add_add_add_comm,← add_mul,h0,one_mul]
      change s*x/z*(a i / x) + t*y/z*(a i / y) + b i = a i / z + b i
      field_simp
      linear_combination a i * hst)
    (div_nonneg (mul_nonneg hs hx.le) hz.le)
    (div_nonneg (mul_nonneg ht hy.le) hz.le) h0
  have hu := mul_le_mul_of_nonneg_left hm hz.le
  change z * log (M z) ≤ _ at hu
  rw [mul_add, ← mul_assoc z, mul_div_cancel₀ _ hz.ne',
    ← mul_assoc z, mul_div_cancel₀ _ hz.ne'] at hu
  simpa only [smul_eq_mul, mul_assoc] using hu

/-- The spatial period is n², the dual time is n² cosh ξ.
Every excited state may be estimated relative to the ground
before removing the divergent scale factor. -/
theorem Section.vacuum_limit (X : Section ι)
    {P : ι → ℝ} {M : ℝ → ℝ} {z : ℝ}
    (hz : 0 < z) (hg : P X.ground = 0) (hp : ∀ i, P i ≤ X.energy i)
    (h : ∀ᶠ n in atTop, HasSum (X.boosted P (n^2) (log (n/√z))) (M n)) :
    Tendsto (fun n => 2*z/n^3 * log (M n)) atTop (𝓝 (-√z * X.offset)) := by
  let L : ℝ → ℝ := fun n => -√z * X.offset * (1 + z * (n⁻¹)^2)
  have hl : Tendsto L atTop (𝓝 (-√z * X.offset)) := by
    simpa [L] using (tendsto_const_nhds (x := -√z * X.offset) |>.mul
      (tendsto_const_nhds (x := (1:ℝ)) |>.add
        (tendsto_const_nhds (x := z) |>.mul (tendsto_inv_atTop_zero.pow 2))))
  have hu : Tendsto (fun n => L n + 2*z * (n⁻¹)^3 * log (X.total (√z))) atTop
      (𝓝 (-√z * X.offset)) := by
    simpa using hl.add ((tendsto_const_nhds (x := 2*z) |>.mul
      (tendsto_inv_atTop_zero.pow 3)).mul_const (log (X.total (√z))))
  have hb : ∀ᶠ n in atTop, L n ≤ 2*z/n^3 * log (M n) ∧
      2*z/n^3 * log (M n) ≤ L n + 2*z * (n⁻¹)^3 * log (X.total (√z)) := by
    filter_upwards [h, eventually_ge_atTop (1:ℝ), eventually_ge_atTop (√z)] with n hn hn1 hn2
    have hn0 : 0 < n := by linarith
    have hs : 0 < √z := sqrt_pos.2 hz
    have hξ : 0 ≤ log (n/√z) := log_nonneg ((one_le_div hs).2 hn2)
    have h₁ := X.boost_lower hg hn
    have h₂ := X.boost_upper (by positivity) hξ hp hn
    rw [exp_neg, exp_log (by positivity), show n^2 * (n/√z)⁻¹ = n * √z by field_simp] at h₂
    have h₃ := log_le_log (exp_pos _) h₁
    rw [log_exp] at h₃
    have h₄ := log_le_log ((exp_pos _).trans_le h₁) (h₂.trans
      (mul_le_mul_of_nonneg_right (X.total_anti hs (le_mul_of_one_le_left hs.le hn1))
        (exp_pos _).le))
    rw [log_mul (X.total_pos hs).ne' (exp_pos _).ne', log_exp] at h₄
    have hh : L n = 2*z/n^3 * (-(n^2) * X.offset * cosh (log (n/√z))) := by
      rw [cosh_eq, exp_neg, exp_log (by positivity)]
      unfold L
      field_simp
      rw [sq_sqrt hz.le]
      ring
    rw [hh]
    have h0 : 0 < 2*z/n^3 := by positivity
    refine ⟨mul_le_mul_of_nonneg_left h₃ h0.le, ?_⟩
    exact (mul_le_mul_of_nonneg_left h₄ h0.le).trans_eq (by ring)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hu (hb.mono fun _ h' => h'.1)
    (hb.mono fun _ h' => h'.2)


private lemma drift {n z : ℝ} (hn : 0 < n) (hz : 0 < z) (e p : ℝ) :
    -(1/√z) * (e * cosh (log (n/√z)) - p * sinh (log (n/√z))) =
    (n * (p-e) / 2) / z + (-(p+e) / (2*n)) := by
  have hs := sqrt_pos.2 hz
  rw [cosh_eq,sinh_eq,exp_neg,exp_log (by positivity)]
  field_simp
  ring_nf
  simp only [sq_sqrt hz.le]
  ring

/-- Duality of the two boosted sums and the momentum bound on the second
cut imply convexity in z = T². The component estimate needs only one sign.
There is no uniform bound on the size of the heat sums in the hypotheses. -/
theorem square_temperature {κ : Type*}
    (X : ℝ → Section ι) (Y : ℝ → Section κ)
    (P : ℝ → ι → ℝ) (Q : ℝ → κ → ℝ)
    (hg : ∀ z, 0 < z → P z (X z).ground = 0)
    (hp : ∀ z, 0 < z → ∀ i, P z i ≤ (X z).energy i)
    (M : ℝ → ℝ → ℝ)
    (h : ∀ n z : ℝ, 0 < n → 0 < z →
      HasSum ((X z).boosted (P z) (n^2) (log (n/√z))) (M n z) ∧
      HasSum ((Y n).boosted (Q n) (1/√z) (log (n/√z))) (M n z)) :
    ConvexOn ℝ (Ioi 0) (fun z => -√z * (X z).offset) := by
  have hm (n : ℝ) (hn : 0 < n) :
      ConvexOn ℝ (Ioi 0) (fun z => z * log (M n z)) := by
    let : Nonempty κ := ⟨(Y n).ground⟩
    let e := fun i => (Y n).energy i + (Y n).offset
    refine trace_perspective (fun i => n*(Q n i-e i)/2) (fun i => -(Q n i+e i)/(2*n)) ?_
    intro z hz
    refine (h n z hn hz).2.congr_fun ?_
    intro i
    exact congrArg exp (drift hn hz _ _).symm
  have ht (z) (hz : 0 < z) : Tendsto (fun n => 2*z/n^3 * log (M n z)) atTop
      (𝓝 (-√z * (X z).offset)) :=
    (X z).vacuum_limit hz (hg _ hz) (hp _ hz)
      ((eventually_gt_atTop 0).mono fun n hn => (h n z hn hz).1)
  refine ⟨convex_Ioi _, ?_⟩
  intro x hx y hy s t hs ht' hst
  have hz : 0 < s*x+t*y := (convex_Ioi (𝕜 := ℝ) 0) hx hy hs ht' hst
  refine le_of_tendsto_of_tendsto (ht _ hz)
    (((ht _ hx).const_mul s).add ((ht _ hy).const_mul t)) ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with n hn
  have hu := (hm n hn).2 hx hy hs ht' hst
  simp only [smul_eq_mul] at hu
  convert! mul_le_mul_of_nonneg_left hu (show 0 ≤ 2/n^3 by positivity) using 1 <;> ring_nf

end Mettapedia.QuantumTheory.YangMills.TransferDefect.Momentum
