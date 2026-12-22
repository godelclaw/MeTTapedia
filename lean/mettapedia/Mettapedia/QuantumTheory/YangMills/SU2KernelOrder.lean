import Mettapedia.Analysis.PositiveKernel
import Mettapedia.QuantumTheory.YangMills.SU2WilsonAveragedClassical

/-!
# Order of the normalized one-link SU(2) kernels

A spherical mean inequality in the quaternion ball gives positive
semidefinite order in the precision. The argument keeps the exact
Haar normalizer and does not use a character expansion.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Finset Mettapedia.Analysis
open scoped Quaternion InnerProductSpace Classical

namespace Mettapedia.QuantumTheory.YangMills.SU2WilsonAveragedKernel
open SU2WilsonBlockPilot (SU2)
open SU2WilsonCoordinates
open SU2WilsonAveragedClassical (Z_eq_radial pairing_one)
open CompactTransferGap.IntegralKernel (integrable_continuous_fun)

theorem one_lt_mass {s : ℝ} (hs : 0 < s) : 1 < Z s 1 := by
  let f (v : SU2) := weight s 1 v + weight s (-1) v - 2
  have hc : Continuous f := by unfold f; fun_prop
  have hi : 0 < ∫ v, f v := by
    refine integral_pos_of_integrable_nonneg_nonzero (x := (1:SU2)) hc
      (integrable_continuous_fun _ hc) ?_ ?_
    · intro v
      change 0 ≤ f v
      simp only [f,weight,ContinuousMap.coe_mk,pairing,inner_neg_right,mul_neg]
      linarith only [Real.add_one_le_exp (s * ⟪quaternion v, (1:ℍ)⟫_ℝ),
        Real.add_one_le_exp (-(s * ⟪quaternion v, (1:ℍ)⟫_ℝ))]
    · apply ne_of_gt
      simp [f,weight,pairing,Quaternion.inner_def]
      linarith only [Real.add_one_lt_exp hs.ne', Real.add_one_le_exp (-s)]
  have he : Z s (-1) = Z s 1 := by simpa using Z_eq_radial s (-1)
  unfold f at hi
  rw [integral_sub (integrable_continuous_fun _ (by fun_prop)) (integrable_const _),
    integral_add (integrable_continuous_fun _ (by fun_prop))
      (integrable_continuous_fun _ (by fun_prop)),integral_const,probReal_univ,one_smul] at hi
  change 0 < Z s 1 + Z s (-1) - 2 at hi
  linarith only [he,hi]

theorem weight_mean (q : ℍ) (t : ℝ) (v : SU2) :
    (∫ w : SU2, weight 1 (q + t • quaternion w) v) = weight 1 q v * Z t 1 := by
  have he (w : SU2) : weight 1 (q + t • quaternion w) v =
      weight 1 q v * weight t (quaternion v) w := by
    simp only [weight,ContinuousMap.coe_mk,pairing,inner_add_right,
      real_inner_smul_right,one_mul,Real.exp_add]
    rw [real_inner_comm (quaternion w)]
  have hz : Z t (quaternion v) = Z t 1 := by simpa using Z_eq_radial t (quaternion v)
  simp_rw [he,integral_const_mul,←hz]
  rfl

theorem mass_mean (q : ℍ) (t : ℝ) :
    (∫ w : SU2, Z 1 (q + t • quaternion w)) = Z 1 q * Z t 1 := by
  have hc : Continuous fun p : SU2 × SU2 => weight 1 (q + t • quaternion p.1) p.2 := by
    simp only [weight,ContinuousMap.coe_mk,pairing]
    fun_prop
  change (∫ w : SU2, ∫ v : SU2, weight 1 (q + t • quaternion w) v) = _
  rw [integral_integral_swap (integrable_continuous_fun _ hc)]
  simp_rw [weight_mean,integral_mul_const]
  rfl

theorem ball_maximum {β : ℝ} {a : ℍ} (ha : ‖a‖ ≤ β) {f : ℍ → ℝ}
    (hc : Continuous f)
    (hm : ∀ q t, (∫ w : SU2, f (q + t • quaternion w)) = f q * Z t 1)
    (hh : ∀ q, ‖q‖ = β → f q ≤ 0) : f a ≤ 0 := by
  let S := Metric.closedBall (0 : ℍ) β
  have he (x : ℍ) : x ∈ S ↔ ‖x‖ ≤ β := by simp [S]
  have hx := (he a).mpr ha
  obtain ⟨q,hq,hmax⟩ := (isCompact_closedBall (0:ℍ) β).exists_isMaxOn
    ⟨a,hx⟩ hc.continuousOn
  apply (hmax hx).trans
  rcases ((he q).mp hq).eq_or_lt with h|h
  · exact hh _ h
  let t := β - ‖q‖
  have ht : 0 < t := sub_pos.mpr h
  have hs (w : SU2) : q + t • quaternion w ∈ S := by
    refine (he _).mpr ((norm_add_le _ _).trans ?_)
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos ht,norm_quaternion,mul_one]
    exact (add_sub_cancel ..).le
  have hi := integral_mono (μ := (volume : Measure SU2))
    (integrable_continuous_fun _ (show Continuous (fun w : SU2 => f (q+t • quaternion w))
      by fun_prop)) (integrable_const (f q)) (fun w => hmax (hs w))
  rw [hm,integral_const,probReal_univ,one_smul] at hi
  by_contra! hpos
  exact (not_lt_of_ge hi) (lt_mul_of_one_lt_right hpos (one_lt_mass ht))

theorem mass_scale (s : ℝ) (q : ℍ) : Z 1 (s • q) = Z s q := by
  simp [Z,weight,pairing,real_inner_smul_right]

theorem rho_scale (s : ℝ) (q : ℍ) (v : SU2) : rho 1 (s • q) v = rho s q v := by
  simp [rho,weight,pairing,real_inner_smul_right,mass_scale]

theorem weight_boundary {β : ℝ} (hβ : 0 ≤ β) {q : ℍ} (hq : ‖q‖ = β) :
    ∃ u : SU2, ∀ v, rho 1 q v = rho β 1 (u⁻¹*v) := by
  obtain ⟨u,hu⟩ : ∃ u : SU2, q = β • quaternion u := by
    rcases hβ.eq_or_lt with h|h
    · rw [← h] at hq ⊢
      exact ⟨1,by simpa using hq⟩
    let x : Metric.sphere (0:ℍ) 1 :=
      ⟨β⁻¹ • q,by simp [norm_smul,Real.norm_eq_abs,abs_of_pos h,hq,h.ne']⟩
    refine ⟨sphereHomeomorph.symm x,?_⟩
    have hu : quaternion (sphereHomeomorph.symm x) = β⁻¹ • q :=
      congrArg Subtype.val (sphereHomeomorph.apply_symm_apply x)
    rw [hu,smul_inv_smul₀ h.ne']
  refine ⟨u,fun v => ?_⟩
  rw [hu,rho_scale]
  have he := rho_frame β u 1 (u⁻¹*v) 1
  simpa [frame_apply] using he


/-- Every linear inequality in finitely many kernel values valid on
the unit sphere holds at weaker precision, with the Haar normalizer
at the new precision. The coefficients can have either sign. -/
theorem rho_test {ι : Type*} [Fintype ι] (v : ι → SU2) (c : ι → ℝ)
    {β : ℝ} {a : ℍ} (ha : ‖a‖ ≤ β) {b : ℝ}
    (hb : ∀ u : SU2, (∑ i, c i * rho β 1 (u⁻¹*v i)) ≤ b) :
    (∑ i, c i * rho 1 a (v i)) ≤ b := by
  let f (q : ℍ) := (∑ i, c i * weight 1 q (v i)) - b * Z 1 q
  have he (q : ℍ) : (∑ i, c i * rho 1 q (v i)) ≤ b ↔ f q ≤ 0 := by
    simp only [f,rho,←mul_div_assoc,←sum_div,div_le_iff₀ (Z_pos _ _),sub_nonpos]
  rw [he]
  refine ball_maximum ha ?_ ?_ ?_
  · simp only [f,weight,ContinuousMap.coe_mk,pairing]
    fun_prop
  · intro q t
    have hc (i) : Continuous (fun w : SU2 => c i * weight 1 (q+t • quaternion w) (v i)) := by
      simp only [weight,ContinuousMap.coe_mk,pairing]
      fun_prop
    unfold f
    rw [integral_sub (integrable_continuous_fun _
      (continuous_finsetSum _ (fun i _ => hc i))) (integrable_continuous_fun _ (by fun_prop)),
      integral_finsetSum _ (fun i _ => integrable_continuous_fun _ (hc i))]
    simp only [integral_const_mul,weight_mean,mass_mean,sub_mul,sum_mul,mul_assoc]
  · intro q hq
    obtain ⟨u,hu⟩ := weight_boundary ((norm_nonneg _).trans ha) hq
    rw [← he]
    simp_rw [hu]
    exact hb u

def linkKernel (β : ℝ) (x y : SU2) : ℝ := rho β 1 (x*y⁻¹)

theorem linkKernel_eq (β : ℝ) (x y : SU2) :
    linkKernel β x y =
      (Z β 1)⁻¹ * Real.exp (β * ⟪quaternion x,quaternion y⟫_ℝ) := by
  simp only [linkKernel,rho,weight,ContinuousMap.coe_mk,pairing_one,quaternion_mul,
    SU2WilsonAveragedLinearization.quaternion_inv_star,Quaternion.inner_def,div_eq_inv_mul]

theorem linkKernel_positive {β : ℝ} (hβ : 0 ≤ β) : PositiveKernel (linkKernel β) := by
  simp_rw [show linkKernel β = fun x y =>
    (Z β 1)⁻¹ * Real.exp (β * ⟪quaternion x,quaternion y⟫_ℝ) by
      funext x y; exact linkKernel_eq ..]
  exact ((PositiveKernel.gram quaternion).scale hβ).exp.scale (inv_nonneg.mpr (Z_pos _ _).le)

theorem left_invariant (β : ℝ) (u x y : SU2) :
    linkKernel β (u*x) (u*y) = linkKernel β x y := by
  simp only [linkKernel,mul_inv_rev,← mul_assoc]
  have he := rho_frame β u u (x*y⁻¹) 1
  have hf : frame u u 1 = 1 := by
    rw [← quaternion_one,frame_quaternion]
    simp
  rw [hf] at he
  simpa only [← mul_assoc] using he


private theorem shift_le {ι : Type*} [Fintype ι] {β : ℝ} (hβ : 0 ≤ β)
    (x : ι → SU2) (a : ι → ℝ) (u : SU2) :
    (∑ i, ∑ j, a i * linkKernel β (u*x i) (x j) * a j) ≤
      ∑ i, ∑ j, a i * linkKernel β (x i) (x j) * a j := by
  have hp := linkKernel_positive hβ
  have hi := hp.form (Sum.elim (fun i => u*x i) x) (Sum.elim a (fun i => -a i))
  have he : (∑ i, ∑ j, a i * linkKernel β (x i) (u*x j) * a j) =
      ∑ i, ∑ j, a i * linkKernel β (u*x i) (x j) * a j := by
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by rw [hp.symm]; ring
  simp only [Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,neg_mul,mul_neg,
    sum_neg_distrib,sum_add_distrib,left_invariant] at hi
  linarith only [hi,he]

/-- Loewner order of the normalized SU(2) link densities, tested on
arbitrary finite lists of group elements. -/
theorem linkKernel_order {s β : ℝ} (hs : 0 ≤ s) (h : s ≤ β) :
    PositiveKernel (fun x y => linkKernel β x y - linkKernel s x y) := by
  have hβ := hs.trans h
  refine PositiveKernel.of_form (fun x y => congrArg₂ (· - ·)
    ((linkKernel_positive hβ).symm x y) ((linkKernel_positive hs).symm x y)) ?_
  intro ι _ x a
  have hh : ‖s • (1:ℍ)‖ ≤ β := by simpa [norm_smul,abs_of_nonneg hs] using h
  have hb (u : SU2) :
      ∑ p : ι × ι, (a p.1 * a p.2) * rho β 1 (u⁻¹ * (x p.1 * (x p.2)⁻¹)) ≤
        ∑ i, ∑ j, a i * linkKernel β (x i) (x j) * a j := by
    rw [Fintype.sum_prod_type]
    refine le_trans (le_of_eq ?_) (shift_le hβ x a u⁻¹)
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by
      rw [linkKernel,mul_assoc u⁻¹]; ring
  have hl := rho_test (fun p : ι × ι => x p.1 * (x p.2)⁻¹) (fun p => a p.1 * a p.2) hh hb
  simp only [mul_sub,sub_mul,sum_sub_distrib,sub_nonneg]
  rw [Fintype.sum_prod_type] at hl
  refine le_trans (le_of_eq ?_) hl
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by
    rw [rho_scale,linkKernel]; ring

end Mettapedia.QuantumTheory.YangMills.SU2WilsonAveragedKernel
