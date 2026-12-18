import Mettapedia.QuantumTheory.YangMills.WilsonPersistentDefect

/-!
# Small row means under the normalized Wilson kernel

For a critical binary cell, half the translated paths of a positive
transverse row agree to first order in chord distance with a single
head. Their scalar projections lose only the square of that error.
A reversal of the noisy output therefore requires a quadratically
small row mean. Conditional on the other links, a fresh transverse
link enters four or five terms by right multiplication. We bound the
probability of a reversal using the exact normalized one-link law,
including a possible zero center.

The path incidence and the subsequent count of surviving locations
are separate from these estimates.
-/

noncomputable section
set_option autoImplicit false

open MeasureTheory Finset
open scoped Quaternion RealInnerProductSpace

namespace Mettapedia.QuantumTheory.YangMills.WilsonDefectRecovery
open SU2WilsonBlockPilot SU2WilsonCoordinates SU2WilsonAveragedKernel
open SU2WilsonAveragedClassical WilsonPersistentDefect

private lemma log_kernel (s : ℝ) (q : ℍ) (v : SU2) :
    Real.log (rho s q v) = s * pairing v q - Real.log (Z s q) := by
  rw [rho, Real.log_div (weight_pos _ _ _).ne' (Z_pos _ _).ne']
  simp [weight]

private lemma log_upper {a : ℝ} (ha : 1 ≤ a) {q : ℍ} (hq : ‖q‖ ≤ 1) (v : SU2) :
    Real.log (rho (a^2) q v) ≤ 3 * Real.log a + 66 := by
  have hc := (abs_le.mp (correction_log (one_le_pow₀ ha : 1 ≤ a^2))).2
  rw [kernelCorrection, Real.log_pow] at hc
  push_cast at hc
  have hz := log_Z_radial_lower (sq_nonneg a) hq
  rw [← Z_eq_radial] at hz
  rw [log_kernel]
  linarith [mul_le_mul_of_nonneg_left (abs_le.mp (abs_pairing_le v q)).2 (sq_nonneg a)]

private lemma log_lower {r : ℝ} (hr : 0 < r) (hr' : r ≤ 1) {u v : SU2}
    (h : ‖quaternion u - quaternion v‖ ≤ r) :
    -3 * Real.log r - 67 ≤ Real.log (rho (r⁻¹^2) (quaternion v) u) := by
  have hi : 1 ≤ r⁻¹ := (one_le_inv₀ hr).mpr hr'
  have hc := (abs_le.mp (correction_log (one_le_pow₀ hi : 1 ≤ r⁻¹^2))).1
  rw [kernelCorrection, Real.log_pow, Real.log_inv] at hc
  push_cast at hc
  rw [log_kernel, Z_eq_radial _ (quaternion v), norm_quaternion, one_smul]
  have hs := (sq_le_sq₀ (norm_nonneg _) hr.le).mpr h
  rw [norm_sub_sq_real, norm_quaternion, norm_quaternion] at hs
  have he : r⁻¹^2 * r^2 = 1 := by rw [← mul_pow, inv_mul_cancel₀ hr.ne', one_pow]
  unfold pairing
  linarith [mul_le_mul_of_nonneg_left hs (sq_nonneg r⁻¹)]

private lemma integrable_link (s : ℝ) (q : ℍ) : Integrable (rho s q) volume :=
  CompactTransferGap.IntegralKernel.integrable_continuous_fun volume
    (continuous_rho.comp ((continuous_const.prodMk continuous_const).prodMk continuous_id))

/-- A Haar small-ball estimate with no condition on the preferred direction.
The comparison density has parameter r⁻² and is centered on any point of S. -/
theorem diameter {a r : ℝ} (ha : 1 ≤ a) (hr : 0 < r) {q : ℍ} (hq : ‖q‖ ≤ 1)
    {S : Set SU2} (hS : MeasurableSet S)
    (hd : ∀ u ∈ S, ∀ v ∈ S, ‖quaternion u - quaternion v‖ ≤ r) :
    (∫ u in S, rho (a^2) q u) ≤ Real.exp 133 * (a * r)^3 := by
  have ha' : 0 < a := by linarith
  have hc : 0 < Real.exp 133 * (a * r)^3 := by positivity
  have hi := integrable_link (a^2) q
  by_cases hr' : r ≤ 1
  · rcases S.eq_empty_or_nonempty with h | ⟨v,hv⟩
    · simpa only [h, setIntegral_empty] using hc.le
    let k := rho (r⁻¹^2) (quaternion v)
    have hk := integrable_link (r⁻¹^2) (quaternion v)
    have hw (u : SU2) (hu : u ∈ S) : rho (a^2) q u ≤ Real.exp 133 * (a*r)^3 * k u := by
      apply (Real.log_le_log_iff (rho_pos _ _ _) (mul_pos hc (rho_pos _ _ _))).mp
      rw [Real.log_mul hc.ne' (rho_pos _ _ _).ne',
        Real.log_mul (Real.exp_ne_zero _) (by positivity), Real.log_exp,
        Real.log_pow, Real.log_mul ha'.ne' hr.ne']
      push_cast
      linarith [log_upper ha hq u, log_lower hr hr' (hd u hu v hv)]
    have hb := setIntegral_mono_on hi.integrableOn (hk.const_mul _).integrableOn hS hw
    rw [integral_const_mul] at hb
    have hh := setIntegral_le_integral (s := S) hk (ae_of_all _ (fun u => (rho_pos _ _ u).le))
    rw [integral_rho] at hh
    exact hb.trans (mul_le_of_le_one_right hc.le hh)
  · have hb := setIntegral_le_integral (s := S) hi (ae_of_all _ (fun u => (rho_pos _ _ u).le))
    rw [integral_rho] at hb
    exact hb.trans (one_le_mul_of_one_le_of_one_le (Real.one_le_exp (by norm_num))
      (one_le_pow₀ (one_le_mul_of_one_le_of_one_le ha (le_of_not_ge hr'))))

section Geometry

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- At least half the paths land in the t-cap at A. The other half can
point anywhere, including directly opposite A. -/
theorem row_lower {A : E} (hA : ‖A‖ = 1) {t : ℝ} (ht : 0 ≤ t)
    {p q : Fin 8 → E} (hp : ∀ i, ‖p i‖ = 1) (hq : ∀ i, ‖q i‖ = 1)
    (hd : ∀ i, ‖A - p i‖ ≤ t) :
    -(4 * t^2) ≤ ⟪A, (∑ i, p i) + ∑ i, q i⟫ := by
  have hb (i : Fin 8) : -(t^2/2) ≤ ⟪A, p i⟫ + ⟪A, q i⟫ := by
    have hu := (sq_le_sq₀ (norm_nonneg _) ht).mpr (hd i)
    rw [norm_sub_sq_real, hA, hp] at hu
    have hv := abs_real_inner_le_norm A (q i)
    rw [hA, hq] at hv
    linarith [abs_le.mp hv]
  have hs := sum_le_sum (s := univ) (fun i _ => hb i)
  rw [inner_add_right, inner_sum, inner_sum]
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat,
    sum_add_distrib] at hs
  linarith

/-- If the noisy direction turns past a right angle with a fixed margin,
the entire unnormalized sum of sixteen paths is quadratically small. -/
theorem reversal {A x y : E} {t : ℝ} (hA : ‖A‖ = 1)
    (hx : -(4 * t^2) ≤ ⟪A, x⟫) (hy : ⟪A, y⟫ ≤ -(1/25))
    (herr : ‖x - ‖x‖ • y‖^2 ≤ 16 * ‖x‖ * t^2) :
    ‖x‖ ≤ 10200 * t^2 := by
  have h : ‖x - ‖x‖ • y‖ ≤ ‖x‖/50 + 200 * t^2 := by
    apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
    nlinarith only [herr, sq_nonneg (‖x‖/50 - 200*t^2)]
  have he := real_inner_le_norm A (x - ‖x‖ • y)
  rw [inner_sub_right, real_inner_smul_right, hA, one_mul] at he
  linarith [mul_le_mul_of_nonneg_left hy (norm_nonneg x)]

end Geometry

/-- If at least four occurrences of a fresh letter have tails within
half a unit of the identity, the coefficient cannot vanish. -/
theorem tails {ι : Type*} [Fintype ι] (hc : 4 ≤ Fintype.card ι)
    (w : ι → ℍ) (hw : ∀ i, ‖w i - 1‖ ≤ 1/2) : 2 ≤ ‖∑ i, w i‖ := by
  have ht := norm_sum_le_of_le (s := univ) (f := fun i => w i - 1) (fun i _ => hw i)
  rw [sum_sub_distrib, sum_const, card_univ, ← Nat.cast_smul_eq_nsmul ℝ, sum_const, card_univ, nsmul_eq_mul] at ht
  have hn := norm_le_norm_sub_add ((Fintype.card ι : ℝ) • (1 : ℍ)) (∑ i, w i)
  rw [norm_sub_rev, norm_smul, norm_one, Real.norm_eq_abs, Nat.abs_cast, mul_one] at hn
  have h4 : (4 : ℝ) ≤ Fintype.card ι := by exact_mod_cast hc
  linarith

/-- Small-ball probability for an ordered affine quaternion row. The
integrated letter is on the left of the coefficient. -/
theorem row_probability {a r : ℝ} (ha : 1 ≤ a) (hr : 0 < r)
    {q b c : ℍ} (hq : ‖q‖ ≤ 1) (hc : 2 ≤ ‖c‖)
    {S : Set SU2} (hS : MeasurableSet S)
    (hs : ∀ v ∈ S, ‖b + quaternion v * c‖ ≤ r) :
    (∫ v in S, rho (a^2) q v) ≤ Real.exp 133 * (a*r)^3 := by
  refine diameter ha hr hq hS fun u hu v hv => ?_
  have h := norm_sub_le (b + quaternion u * c) (b + quaternion v * c)
  rw [add_sub_add_left_eq_sub, ← sub_mul, norm_mul] at h
  linarith [hs u hu, hs v hv, mul_le_mul_of_nonneg_left hc (norm_nonneg (quaternion u - quaternion v))]

/-- A reversal is measured against the actual kernel discrepancy squared
2 (‖M‖ - ⟪y,M⟫), with x = 16 M. We integrate the fresh input link.
The output may be chosen separately for every input in the event. -/
theorem reversal_probability {a t : ℝ} (ha : 1 ≤ a) (ht : 0 < t)
    {q b c : ℍ} (hq : ‖q‖ ≤ 1) (hc : 2 ≤ ‖c‖) {A : ℍ} (hA : ‖A‖ = 1)
    {S : Set SU2} (hS : MeasurableSet S)
    (hs : ∀ v ∈ S, let x := b + quaternion v * c;
                   -(4 * t^2) ≤ ⟪A, x⟫ ∧
                   ∃ y : SU2, ⟪A, quaternion y⟫ ≤ -(1/25) ∧
                     (‖x‖ - pairing y x) / 8 ≤ t^2) :
    (∫ v in S, rho (a^2) q v) ≤ Real.exp 133 * (a * (10200 * t^2))^3 := by
  refine row_probability (b := b) ha (by positivity) hq hc hS fun v hv => ?_
  let x := b + quaternion v * c
  obtain ⟨hl,y,hy,hd⟩ := hs v hv
  refine reversal hA hl hy ?_
  change ‖x - ‖x‖ • quaternion y‖^2 ≤ 16 * ‖x‖ * t^2
  change (‖x‖ - ⟪quaternion y, x⟫) / 8 ≤ t^2 at hd
  rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _),
    norm_quaternion, real_inner_smul_right, real_inner_comm (quaternion y)]
  linarith [mul_le_mul_of_nonneg_left hd (norm_nonneg x)]

end Mettapedia.QuantumTheory.YangMills.WilsonDefectRecovery
