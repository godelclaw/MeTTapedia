import Mettapedia.Analysis.BinomialWhitening
import Mettapedia.Analysis.LocalizedLogDet

/-!
# Local Gaussian substitution and its determinant

An upper and a lower spectral bound give a finite polynomial filter
with positive determinant. Its precision error depends on the
polynomial degree and the spectral ratio. The relative Jacobian
error for two precisions charges the changed entries only.
-/

set_option autoImplicit false
noncomputable section

open Matrix Finset

namespace Mettapedia.Analysis.BinomialWhitening

open LocalizedLogDet

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {A B : Matrix ι ι ℝ} {r c d : ℝ}

lemma step_pos (h : Window A c d) (hd : 0 < d) : (step d A).PosSemidef := by
  refine PosSemidef.of_dotProduct_mulVec_nonneg (h.step_bound hd).symm fun v ↦ ?_
  simp only [star_trivial, step, sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub,
    dotProduct_smul, smul_eq_mul]
  exact sub_nonneg.mpr ((inv_mul_le_iff₀ hd).mpr (h.upper _))

lemma filter_pos (h : A.PosSemidef) (l : ℕ) : (filterPoly l A).PosDef := by
  rw [filterPoly, sum_range_succ', weight_zero, pow_zero, one_smul, add_comm]
  exact PosDef.one.add_posSemidef
    (posSemidef_sum _ fun k _ ↦ (h.pow _).smul (weight_pos _).le)

lemma error_pos (h : A.PosSemidef) (l : ℕ) : (error l A).PosSemidef :=
  posSemidef_sum _ fun k _ ↦ (h.pow _).smul (probability_pos l k).le

private lemma average {l : ℕ} (f : ℕ → ℝ) (u : ℝ)
    (h : ∀ k ∈ range (l+1), |f k| ≤ u) :
    |∑ k ∈ range (l+1), probability l k * f k| ≤ u := by
  apply (abs_sum_le_sum_abs _ _).trans
  refine (sum_le_sum (g := fun k ↦ probability l k * u) fun k hk ↦ ?_).trans_eq ?_
  · rw [abs_mul, abs_of_pos (probability_pos l k)]
    exact mul_le_mul_of_nonneg_left (h k hk) (probability_pos l k).le
  · rw [← Finset.sum_mul, probability_sum, one_mul]

private lemma ray (h : Bound A r) (hr : 0 < r) (n : ℕ) (v : ι → ℝ) :
    |v ⬝ᵥ (A^n *ᵥ v)| ≤ r^n * (v ⬝ᵥ v) := by
  let w := A^n *ᵥ v
  have hp (x : ι → ℝ) : 0 ≤ x ⬝ᵥ x := sum_nonneg fun _ _ ↦ mul_self_nonneg _
  have hp' := hp (r^n • v + w)
  have hm := hp (r^n • v - w)
  have hw : w ⬝ᵥ w ≤ (r^n)^2 * (v ⬝ᵥ v) := h.power hr _ _
  simp only [add_dotProduct, sub_dotProduct, smul_dotProduct, dotProduct_add, dotProduct_sub,
    dotProduct_smul, smul_eq_mul, dotProduct_comm w v] at hp' hm
  change |v ⬝ᵥ w| ≤ _
  rw [abs_le]
  constructor <;> apply le_of_mul_le_mul_left _ (pow_pos hr n) <;> linarith

theorem error_bound (h : Bound A r) (ha : A.PosSemidef) (hr : 0 < r) (hr' : r < 1)
    (l : ℕ) : Bound (error l A) (r^(l+1)) := by
  refine ⟨(error_pos ha _).isHermitian, fun v ↦ ?_⟩
  simp only [error, Matrix.sum_mulVec, dotProduct_sum, smul_mulVec, dotProduct_smul, smul_eq_mul]
  refine average _ _ fun k _ ↦ (ray h hr _ v).trans ?_
  exact mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hr.le hr'.le (by omega))
    (sum_nonneg fun _ _ ↦ mul_self_nonneg _)

/-- Finite polynomial applied to the unscaled precision. -/
def change (l : ℕ) (d : ℝ) (A : Matrix ι ι ℝ) :=
  Real.sqrt d⁻¹ • filterPoly l (step d A)

theorem change_pos (h : Window A c d) (hd : 0 < d) (l : ℕ) :
    (change l d A).PosDef :=
  (filter_pos (step_pos h hd) l).smul (by positivity : 0 < Real.sqrt d⁻¹)

theorem change_eq (A : Matrix ι ι ℝ) (hd : 0 < d) (l : ℕ) :
    change l d A * A * change l d A = 1 - error l (step d A) := by
  rw [← whitening, show 1 - step d A = d⁻¹ • A by simp [step], change, Matrix.smul_mul,
    Matrix.smul_mul, Matrix.mul_smul, smul_smul, Real.mul_self_sqrt (by positivity),
    Matrix.mul_smul, Matrix.smul_mul]

theorem precision_error (h : Window A c d) (hc : 0 < c) (hd : c < d) (l : ℕ) :
    Bound (1 - change l d A * A * change l d A) ((1-c/d)^(l+1)) := by
  have hp := hc.trans hd
  rw [change_eq _ hp, sub_sub_cancel]
  exact error_bound (h.step_bound hp) (step_pos h hp)
    (sub_pos.mpr ((div_lt_one hp).mpr hd)) (sub_lt_self _ (by positivity)) l

/-- An error power samples only long walks. The same choice of lengths
is used for both matrices, preserving cancellation in the difference. -/
theorem trace_reduction (A B : Matrix ι ι ℝ) (l m n : ℕ) {u : ℝ}
    (h : ∀ t, n + m*(l+1) ≤ t → t ≤ n + m*(2*l+1) →
      |(A^t).trace - (B^t).trace| ≤ u) :
    |((error l A)^m * A^n).trace - ((error l B)^m * B^n).trace| ≤ u := by
  induction m generalizing n with
  | zero => simpa using h n (by simp) (by simp)
  | succ m ih =>
    rw [pow_succ, pow_succ (error l B), Matrix.mul_assoc, Matrix.mul_assoc]
    have recStep (X : Matrix ι ι ℝ) :
        (error l X ^ m * (error l X * X^n)).trace =
        ∑ k ∈ range (l+1), probability l k *
          (error l X ^ m * X^(l+k+1+n)).trace := by
      conv_lhs =>
        arg 1
        arg 2
        rw [error, Matrix.sum_mul]
      simp only [Matrix.mul_sum, Matrix.trace_sum, Matrix.smul_mul, Matrix.mul_smul, trace_smul,
        smul_eq_mul, pow_add _ (l+_+1) n]
    rw [recStep, recStep, ← sum_sub_distrib]
    simp_rw [← mul_sub]
    refine average _ _ fun k hk ↦ ih _ fun t hlo hhi ↦ h t ?_ ?_
    · rw [Nat.succ_mul]
      omega
    · rw [Nat.succ_mul]
      have := mem_range.mp hk
      omega

theorem error_closed (ha : Bound A r) (hb : Bound B r) (hr : 0 < r) (hr' : r < 1)
    (l n : ℕ) :
    |closed (error l A) n - closed (error l B) n| ≤
      (r^(l+1))^n * ((2*l+1 : ℝ) * r^l * total (A-B)) := by
  rw [closed, closed, ← sub_div, abs_div, abs_of_pos (by positivity : 0 < (n+1 : ℝ))]
  apply (div_le_iff₀ (by positivity)).mpr
  rw [← Matrix.mul_one (error l A ^ _), ← pow_zero A,
    ← Matrix.mul_one (error l B ^ _), ← pow_zero B]
  apply trace_reduction
  intro t hlo hhi
  simp only [zero_add] at hlo hhi
  cases t with
  | zero => have : 0 < (n+1)*(l+1) := by positivity
            omega
  | succ t =>
    have h := ha.walk hb hr t 0
    rw [pow_zero, Matrix.one_mul, trace_sub, Nat.add_zero] at h
    have hu : (t:ℝ)+1 ≤ (n+1 : ℝ)*(2*l+1) := by exact_mod_cast hhi
    rw [Nat.succ_mul, mul_comm n] at hlo
    have hl := pow_le_pow_of_le_one hr.le hr'.le
      (show (l+1)*n+l ≤ t by omega)
    have ht := total_nonneg (A-B)
    refine h.trans ((mul_le_mul hu (mul_le_mul_of_nonneg_right hl ht)
      (by positivity) (by positivity)).trans_eq ?_)
    rw [pow_add, pow_mul]
    ring

theorem error_logdet (ha : Bound A r) (hb : Bound B r)
    (pa : A.PosSemidef) (pb : B.PosSemidef) (hr : 0 < r) (hr' : r < 1)
    (l : ℕ) :
    |Real.log (1-error l A).det - Real.log (1-error l B).det| ≤
      (1-r^(l+1))⁻¹ * ((2*l+1 : ℝ) * r^l * total (A-B)) := by
  have ht := pow_lt_one₀ hr.le hr' (Nat.succ_ne_zero l)
  have he := (error_bound ha pa hr hr' l).series ht 0
  have hf := (error_bound hb pb hr hr' l).series ht 0
  simp only [tail, Nat.add_zero, range_zero, sum_empty, sub_zero] at he hf
  have hg := (hasSum_geometric_of_lt_one (pow_nonneg hr.le _) ht).mul_right
    ((2*l+1 : ℝ) * r^l * total (A-B))
  have hh := (he.sub hf).norm_le_of_bounded hg fun n ↦ by
    simpa only [Real.norm_eq_abs] using error_closed ha hb hr hr' l n
  rwa [Real.norm_eq_abs, neg_sub_neg, abs_sub_comm] at hh

/-- Twice the logarithmic Jacobian plus the log determinant of the
precision is the log determinant of the small correction to identity. -/
theorem change_log (ha : Window A c d) (hc : 0 < c) (hd : 0 < d) (l : ℕ) :
    Real.log (1-error l (step d A)).det =
      2 * Real.log (change l d A).det + Real.log A.det := by
  have hp := (change_pos ha hd l).det_pos.ne'
  have hu := (ha.det_pos hc).ne'
  rw [← change_eq _ hd, det_mul, det_mul, Real.log_mul (mul_ne_zero hp hu) hp,
    Real.log_mul hp hu]
  ring

/-- Relative Jacobian estimate with no factor of the number of variables. -/
theorem change_comparison (ha : Window A c d) (hb : Window B c d)
    (hc : 0 < c) (hd : c < d) (l : ℕ) :
    |2 * (Real.log (change l d A).det - Real.log (change l d B).det) +
      (Real.log A.det - Real.log B.det)| ≤
    (1-(1-c/d)^(l+1))⁻¹ * ((2*l+1 : ℝ) * (1-c/d)^l * (d⁻¹ * total (A-B))) := by
  have hp := hc.trans hd
  have h := error_logdet (ha.step_bound hp) (hb.step_bound hp) (step_pos ha hp)
    (step_pos hb hp) (sub_pos.mpr ((div_lt_one hp).mpr hd)) (sub_lt_self _ (by positivity)) l
  rw [change_log ha hc hp, change_log hb hc hp, total_step hp] at h
  convert h using 2
  ring

end Mettapedia.Analysis.BinomialWhitening
