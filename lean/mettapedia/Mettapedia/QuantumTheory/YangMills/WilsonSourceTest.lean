import Mettapedia.QuantumTheory.YangMills.WilsonHaarVolume

/-!
# Comparing maximum and integral tests on the Wilson trajectory

At any depth the change in the maximum log density under a uniform
plaquette source and the change in log partition function bound one
another. The comparison at a smaller source pays an explicit constant
per site and one logarithm of the source for the whole torus.
-/

set_option autoImplicit false
noncomputable section

open Finset MeasureTheory Real
open scoped Classical Quaternion

namespace Mettapedia.QuantumTheory.YangMills.SU2CenteredBlock.HaarVolume

open CenteredConnectors
open SU2WilsonBlockPilot (SU2)
open SU2WilsonBlockIntegration (potential potential_bounds)
open SU2WilsonBlockIntegration.Thermal (laplace laplace_pos)
open SU2WilsonAveragedClassical (kernelCorrection kernelCorrection_eq_neg_log_laplace)
open CompactTransferGap.IntegralKernel (integrable_continuous_fun)
open Wall (Variation Config log_pair)
open WilsonBlockElimination (partition_pos)

variable {n : Axis → ℕ} [∀ i, NeZero (n i)]
  {W : C(Config n,ℝ)} {h K a R : ℝ}

def maximumChange (W : C(Config n,ℝ)) (h : ℝ) :=
  log ‖tilt W h‖ - log ‖W‖

def integralChange (W : C(Config n,ℝ)) (h : ℝ) :=
  log (∫ U, tilt W h U) - log (∫ U, W U)

def difference (v : ℕ) (s z : ℝ) :=
  (3*(v:ℝ)+1) * kernelCorrection z - (3*(v:ℝ)-3) * kernelCorrection s

omit [∀ i, NeZero (n i)] in
lemma norm_positive (hw : ∀ U, 0 < W U) : 0 < ‖W‖ :=
  (hw 1).trans_le ((le_abs_self _).trans (W.norm_coe_le_norm 1))

omit [∀ i, NeZero (n i)] in
lemma norm_point (hw : ∀ U, 0 < W U) : ∃ U, W U = ‖W‖ := by
  obtain ⟨U,_,hm⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty W.continuous.continuousOn
  refine ⟨U,le_antisymm ((le_abs_self _).trans (W.norm_coe_le_norm U)) ?_⟩
  apply (ContinuousMap.norm_le _ (hw _).le).mpr
  exact fun V => by rw [Real.norm_eq_abs,abs_of_pos (hw _)]; exact hm (Set.mem_univ _)

theorem maximum_le (hw : ∀ U, 0 < W U) (hg : Invariant W) (hk : 0 ≤ K)
    (hp : Variation univ W K) (hh : 0 ≤ h) :
    maximumChange W h ≤ 2 * integralChange W h +
      difference (Fintype.card (Box n)) h (4*K+24*h) := by
  let J := wilson (unit n) h
  have hj : ∀ U, 0 < J U := fun U => exp_pos _
  have hx := upper n hh
  have ht := log_le_log (partition_pos volume J hj) hx
  rw [log_exp,Nat.cast_mul,Nat.cast_sub (Fintype.card_pos (α := Box n)),
    Nat.cast_one, Nat.cast_ofNat] at ht
  have he := log_pair W (tilt W h) J hw (tilt_pos hw _) hj (c := log ‖W‖) (by
    intro U
    have hu := log_le_log (hw U) ((le_abs_self _).trans (W.norm_coe_le_norm U))
    rw [tilt_apply,log_mul (hw _).ne' (exp_pos _).ne', log_exp]
    simp only [J,wilson,ContinuousMap.coe_mk, log_exp]
    linarith only [hu])
  obtain ⟨U,hu⟩ := norm_point (tilt_pos hw h)
  have hl := lower hw hg hk hp hh U
  rw [hu] at hl
  unfold maximumChange integralChange difference
  linarith only [hl,he,ht]

theorem log_tilt_upper (hw : ∀ U, 0 < W U) (h : ℝ) (ha : 0 ≤ a) :
    log (∫ U, tilt W h U) ≤ log ‖tilt W (h+a)‖ -
      (3*(Fintype.card (Box n) : ℝ)-3) * kernelCorrection a := by
  let J := wilson (unit n) a
  have hu : (∫ U, tilt W h U) ≤ ‖tilt W (h+a)‖ * (∫ U, J U) := by
    rw [← integral_const_mul]
    refine integral_mono (integrable_continuous_fun _ (tilt W h).continuous)
      ((integrable_continuous_fun _ J.continuous).const_mul _) fun U => ?_
    have he : tilt W h U = tilt W (h+a) U * J U := by
      rw [tilt_apply,tilt_apply,mul_assoc]
      simp only [J,wilson,ContinuousMap.coe_mk,← exp_add]
      ring_nf
    rw [he]
    exact mul_le_mul_of_nonneg_right
      ((le_abs_self _).trans ((tilt W (h+a)).norm_coe_le_norm U)) (exp_pos _).le
  have hj : ∀ U, 0 < J U := fun U => exp_pos _
  have hx := log_le_log (partition_pos volume (tilt W h) (tilt_pos hw h)) hu
  rw [log_mul (norm_positive (tilt_pos hw _)).ne' (partition_pos volume J hj).ne'] at hx
  have ht := log_le_log (partition_pos volume J hj) (upper n ha)
  rw [log_exp,Nat.cast_mul,Nat.cast_sub (Fintype.card_pos (α := Box n)),
    Nat.cast_one,Nat.cast_ofNat] at ht
  linarith only [hx,ht]

theorem integral_le (hw : ∀ U, 0 < W U) (hg : Invariant W) (hk : 0 ≤ K)
    (hp : Variation univ W K) (h : ℝ) (ha : 0 ≤ a) :
    integralChange W h ≤ maximumChange W (h+a) +
      difference (Fintype.card (Box n)) a (4*K) := by
  obtain ⟨U,hU⟩ := norm_point hw
  have he : tilt W 0 = W := by ext V; simp [tilt_apply]
  have hl := lower hw hg hk hp (le_refl 0) U
  rw [he,hU,mul_zero,add_zero] at hl
  unfold maximumChange integralChange difference
  linarith only [log_tilt_upper hw h ha,hl]


lemma correction_gap {s z : ℝ} (hs : 0 ≤ s) (hr : 1 ≤ R) (hu : z ≤ R*s) :
    kernelCorrection z ≤ kernelCorrection s + 3/2*log R := by
  have hh : 0 < R := by linarith
  have hL : laplace (R*s) ≤ laplace z := by
    refine integral_mono (integrable_continuous_fun _ (by fun_prop))
      (integrable_continuous_fun _ (by fun_prop)) fun x => ?_
    exact exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (neg_le_neg hu) (potential_bounds x).1)
  have he := log_le_log (laplace_pos _) hL
  rw [← neg_le_neg_iff,← kernelCorrection_eq_neg_log_laplace,
    ← kernelCorrection_eq_neg_log_laplace] at he
  have ht := SU2WilsonForwardNoise.one_link (inv_pos.mpr hh)
    (inv_le_one_of_one_le₀ hr) (mul_nonneg hh.le hs) (1:ℍ) 1
  have hz : SU2WilsonForwardNoise.square 1 1 = 0 := by
    simp [SU2WilsonForwardNoise.square,SU2WilsonAveragedClassical.pairing_one]
  rw [hz,mul_zero,add_zero,log_inv,inv_mul_cancel_left₀ hh.ne',
    Exterior.peak_eq,Exterior.peak_eq] at ht
  linarith only [he,ht]

def charge (v : ℕ) (s R : ℝ) :=
  (3*(v:ℝ)+1) * (3/2 * log R) + 8 + 6 * log (1+s)

/-- Four unmatched variables cost a single logarithmic term for the entire volume. -/
theorem difference_bound {s z : ℝ} (v : ℕ) (hs : 0 ≤ s) (hr : 1 ≤ R) (hu : z ≤ R*s) :
    difference v s z ≤ charge v s R := by
  unfold difference charge
  linarith only [mul_le_mul_of_nonneg_left (correction_gap hs hr hu)
    (by positivity : 0 ≤ 3*(v:ℝ)+1), Exterior.logarithmic hs]


theorem compare (hw : ∀ U, 0 < W U) (hg : Invariant W) (hk : 0 ≤ K)
    (hp : Variation univ W K) (ha : 0 ≤ a) (hah : a ≤ h) (hr : 1 ≤ R)
    (hu : 4*K+24*h ≤ R*a) :
    let v := Fintype.card (Box n)
    maximumChange W h ≤ 2 * integralChange W h + charge v h R ∧
    integralChange W h ≤ maximumChange W (h+a) + charge v a R := by
  have hh := ha.trans hah
  exact ⟨(maximum_le hw hg hk hp hh).trans (add_le_add_right
    (difference_bound _ hh hr (hu.trans (mul_le_mul_of_nonneg_left hah (by linarith)))) _),
    (integral_le hw hg hk hp h ha).trans (add_le_add_right
      (difference_bound _ ha hr (by linarith only [hu,hh])) _)⟩

open SU2WilsonAveragedKernel (rho rho_pos)
open SU2WilsonAngularPrice (row)

/-- The last link precision alone controls the output, for every positive input. -/
theorem output_variation {s : ℝ} (k : ℕ) (hs : 0 ≤ s)
    {G : C(Config (dilate k n),ℝ)} (hw : ∀ U, 0 < G U) :
    Variation univ ((rectangle k n).output s G) s := by
  intro X _ V
  let B := rectangle k n
  let F (A : Config n) : C(Config (dilate k n),ℝ) :=
    ⟨fun U => G U * B.density s (A,U),
      G.continuous.mul ((B.density s).continuous.comp (continuous_const.prodMk continuous_id))⟩
  have hf (A U) : 0 < F A U := mul_pos (hw U) (B.density_pos ..)
  apply log_pair (F V) (F (X*V)) (F (X⁻¹*V)) (hf _) (hf _) (hf _)
  intro U
  have he (A) : log (F A U) = log (G U) + ∑ l, log (rho s (B.center U l) (A l)) := by
    refine (Real.log_mul (hw U).ne' (B.density_pos ..).ne').trans ?_
    change log (G U) + log (∏ l, rho s (B.center U l) (A l)) = _
    rw [Real.log_prod fun _ _ => (rho_pos ..).ne']
  rw [he,he,he,mul_add,show ∀ x y z t : ℝ, 2*x + y - (x+z) - (x+t) = y-z-t by
    intros; ring, mul_sum,← sum_sub_distrib,← sum_sub_distrib,Wall.square,mul_sum]
  refine sum_le_sum fun l _ => ?_
  obtain ⟨A,hA,hf⟩ := Wall.principal (X l)
  have hc : ‖B.center U l‖ ≤ 1 - (0:ℝ) := by
    rw [sub_zero]
    exact norm_mean_le ..
  have ht := row hs le_rfl (by norm_num) hc 1 (V l)
    (hf.trans_le (Real.arccos_le_pi _)) le_rfl le_rfl
  simpa only [SU2WilsonAngularPrice.mean,zero_smul,add_zero,hA,hf,zero_mul,sub_zero,one_pow,mul_one,
    mul_zero,Pi.mul_apply,Pi.inv_apply] using ht


/-- No hypothesis on earlier precisions, the initial coupling or the number
of layers. The two comparison charges use the final precision. -/
theorem generated (β : ℝ) (n : Axis → ℕ) [∀ i, NeZero (n i)]
    (r : Schedule) (k : ℕ) {s : ℝ} (hs : 0 ≤ s)
    (ha : 0 ≤ a) (hah : a ≤ h) (hr : 1 ≤ R) (hu : 4*s+24*h ≤ R*a) :
    let W := evolve β n ((k,s)::r)
    let v := Fintype.card (Box n)
    maximumChange W h ≤ 2 * integralChange W h + charge v h R ∧
    integralChange W h ≤ maximumChange W (h+a) + charge v a R :=
  compare (evolve_pos _ _ _) (evolve_gauge _ _ _) hs
    (output_variation k hs (evolve_pos β (dilate k n) r)) ha hah hr hu

end Mettapedia.QuantumTheory.YangMills.SU2CenteredBlock.HaarVolume
