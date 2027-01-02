import Mettapedia.QuantumTheory.YangMills.WilsonGeneratedFisher

/-!
# Finite changes of the generated conditional mean

At fixed output the likelihood ratios of the changed posteriors have
a Gram matrix given off the diagonal by four values of the generated
density. A short rotation bounds the diagonal without any lower
bound on the length of the averaged path. The row estimate controls
the sum of squared changes by the true discarded variance.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Finset
open scoped Quaternion RealInnerProductSpace

namespace Mettapedia.QuantumTheory.YangMills.WilsonOutputComparison

open WilsonBlockElimination WilsonGeneratedFisher
open SU2WilsonAveragedKernel SU2WilsonBlockPilot SU2WilsonCoordinates

section Rows

variable {ι : Type*} [Fintype ι] {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] (μ : Measure X) [IsProbabilityMeasure μ]

private theorem quadratic_row (a : ι → ι → ℝ) (hs : ∀ i j, a i j = a j i)
    {C : ℝ} (hb : ∀ i, ∑ j, |a i j| ≤ C) (x : ι → ℝ) :
    ∑ i, ∑ j, x i * x j * a i j ≤ C * ∑ i, x i ^ 2 := by
  let f (i j : ι) := x i ^ 2 * |a i j|
  have hh (i j : ι) : 2 * (x i * x j * a i j) ≤ f i j + f j i := by
    unfold f
    rw [← hs i j, ← add_mul, ← mul_assoc]
    have h : |2 * (x i * x j)| ≤ x i ^ 2 + x j ^ 2 :=
      abs_le.mpr ⟨by nlinarith [sq_nonneg (x i + x j)], by nlinarith [sq_nonneg (x i - x j)]⟩
    exact (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_mul_of_nonneg_right h (abs_nonneg _))
  have hb' : ∑ i, ∑ j, f i j ≤ C * ∑ i, x i ^ 2 := by
    rw [mul_sum]
    refine sum_le_sum fun i _ ↦ ?_
    unfold f
    rw [← mul_sum, mul_comm C]
    exact mul_le_mul_of_nonneg_left (hb i) (sq_nonneg _)
  have he : ∑ i, ∑ j, f j i = ∑ i, ∑ j, f i j := sum_comm
  have H := sum_le_sum (s := univ) (fun i _ ↦ sum_le_sum (s := univ) (fun j _ ↦ hh i j))
  simp only [sum_add_distrib, ← mul_sum, he] at H
  linarith

/-- Bessel's estimate with an absolute covariance row bound in a weighted law. -/
theorem sum_covariance_sq_le (W : C(X,ℝ)) (hW : ∀ x, 0 < W x) (F : C(X,ℝ))
    (L : ι → C(X,ℝ)) {C : ℝ} (hc : 0 ≤ C)
    (h : ∀ i, ∑ j, |covariance μ W (L i) (L j)| ≤ C) :
    ∑ i, covariance μ W (L i) F ^ 2 ≤ C * covariance μ W F F := by
  let a i := covariance μ W (L i) F
  let G := ∑ i, a i • L i
  have he : covariance μ W G F = ∑ i, a i ^ 2 := by
    have H := covariance_sum μ W univ ({()} : Finset Unit) (fun i ↦ a i • L i) (fun _ ↦ (1:ℝ) • F)
    simp only [sum_singleton, covariance_smul] at H
    simpa [G, a, sq] using H
  have hb : covariance μ W G G ≤ C * ∑ i, a i ^ 2 := by
    unfold G
    rw [covariance_sum]
    simp only [covariance_smul]
    exact quadratic_row (fun i j ↦ covariance μ W (L i) (L j))
      (fun i j ↦ by rw [covariance,covariance,mul_comm (L i),mul_comm (expectation μ W (L i))]) h a
  have h1 := (covariance_sq_le μ W G F hW).trans
    (mul_le_mul_of_nonneg_right hb (covariance_self_nonneg μ W F hW))
  rw [he,sq, mul_comm C, mul_assoc] at h1
  change (∑ i, a i ^ 2) ≤ _
  rcases (sum_nonneg (s := univ) (fun i _ ↦ sq_nonneg (a i))).eq_or_lt with hz | hp
  · rw [← hz]
    exact mul_nonneg hc (covariance_self_nonneg μ W F hW)
  · exact le_of_mul_le_mul_left h1 hp

end Rows

section Likelihood

variable {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] (μ : Measure X) [IsProbabilityMeasure μ]

/-- Likelihood of a second positive weighted law relative to the first. -/
def likelihood (W A : C(X,ℝ)) (hW : ∀ x, 0 < W x) : C(X,ℝ) :=
  ⟨fun x ↦ A x / W x * ((∫ y, W y ∂μ) / ∫ y, A y ∂μ),
    (A.continuous.div W.continuous (fun x ↦ (hW x).ne')).mul continuous_const⟩

theorem expectation_likelihood (W A : C(X,ℝ)) (hW : ∀ x, 0 < W x)
    (F : C(X,ℝ)) :
    expectation μ W (likelihood μ W A hW * F) = expectation μ A F := by
  have hw := (partition_pos μ W hW).ne'
  simp only [expectation, ContinuousMap.mul_apply, likelihood, ContinuousMap.coe_mk]
  have he (x : X) : W x * (A x / W x * ((∫ y, W y ∂μ) / ∫ y, A y ∂μ) * F x) =
      A x * F x * ((∫ y, W y ∂μ) / ∫ y, A y ∂μ) := by
    have := (hW x).ne'
    field_simp
  simp_rw [he]
  rw [integral_mul_const,div_eq_mul_inv (∫ y, W y ∂μ)]
  field_simp

theorem likelihood_mean (W A : C(X,ℝ)) (hW : ∀ x, 0 < W x) (hA : ∀ x, 0 < A x) :
    expectation μ W (likelihood μ W A hW) = 1 := by
  simpa only [mul_one,expectation_one μ A hA] using expectation_likelihood μ W A hW 1

theorem covariance_likelihood (W A : C(X,ℝ)) (hW : ∀ x, 0 < W x)
    (hA : ∀ x, 0 < A x) (F : C(X,ℝ)) :
    covariance μ W (likelihood μ W A hW) F = expectation μ A F - expectation μ W F := by
  rw [covariance,expectation_likelihood,likelihood_mean μ W A hW hA,one_mul]

/-- A bound on the unnormalized product propagates through all three
normalizers. -/
theorem likelihood_moment_le (W A B J : C(X,ℝ)) (hW : ∀ x, 0 < W x)
    (hA : ∀ x, 0 < A x) (hB : ∀ x, 0 < B x) {c : ℝ}
    (h : ∀ x, A x * B x ≤ c * (W x * J x)) :
    expectation μ W (likelihood μ W A hW * likelihood μ W B hW) ≤
      c * (((∫ x, W x ∂μ) * ∫ x, J x ∂μ) /
        ((∫ x, A x ∂μ) * ∫ x, B x ∂μ)) := by
  have hwa := partition_pos μ W hW
  have ha := partition_pos μ A hA
  have hb := partition_pos μ B hB
  rw [expectation_likelihood,expectation,div_le_iff₀ ha]
  let d := c * (∫ x, W x ∂μ) / ∫ x, B x ∂μ
  calc
    _ ≤ ∫ x, d * J x ∂μ := by
      apply integral_mono (CompactTransferGap.IntegralKernel.integrable_continuous_fun μ
        (by fun_prop)) (CompactTransferGap.IntegralKernel.integrable_continuous_fun μ (by fun_prop))
      intro x
      simp only [likelihood,ContinuousMap.coe_mk,d]
      have hp := hW x
      field_simp
      linarith only [h x]
    _ = _ := by
      rw [integral_const_mul]
      unfold d
      field_simp

/-- For changes to different factors the posterior cross moment is
exactly the cross ratio of the four marginal weights. -/
theorem likelihood_cross (W A B J : C(X,ℝ)) (hW : ∀ x, 0 < W x)
    (h : ∀ x, A x * B x = W x * J x) :
    expectation μ W (likelihood μ W A hW * likelihood μ W B hW) =
      ((∫ x, W x ∂μ) * ∫ x, J x ∂μ) / ((∫ x, A x ∂μ) * ∫ x, B x ∂μ) := by
  rw [expectation_likelihood,expectation]
  have he (x : X) : A x * likelihood μ W B hW x =
      J x * ((∫ y, W y ∂μ) / ∫ y, B y ∂μ) := by
    simp only [likelihood,ContinuousMap.coe_mk]
    rw [← mul_assoc, ← mul_div_assoc (A x) (B x), h, mul_div_cancel_left₀ _ (hW x).ne']
  simp_rw [he]
  rw [integral_mul_const, div_eq_mul_inv (∫ y, W y ∂μ), div_eq_mul_inv,
    div_eq_mul_inv,mul_inv]
  ring

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem weighted_changes (W : C(X,ℝ)) (hW : ∀ x, 0 < W x)
    (A : ι → C(X,ℝ)) (hA : ∀ i x, 0 < A i x) (t : ι → ℝ)
    (ht : ∀ i, 0 ≤ t i) {B d r : ℝ} (hb : 0 ≤ B)
    (hB : ∀ i, t i ≤ B) (hd : 0 ≤ d) (hr : 0 ≤ r)
    (hdiag : ∀ i, t i * expectation μ W (likelihood μ W (A i) hW *
      likelihood μ W (A i) hW) ≤ d)
    (hrow : ∀ i, ∑ j ∈ univ.erase i, |expectation μ W (likelihood μ W (A i) hW *
      likelihood μ W (A j) hW) - 1| ≤ r) (F : C(X,ℝ)) :
    ∑ i, t i * (expectation μ (A i) F - expectation μ W F)^2 ≤
      (d + B*r) * covariance μ W F F := by
  let L i := likelihood μ W (A i) hW
  have hm i : expectation μ W (L i) = 1 := likelihood_mean μ W _ hW (hA i)
  let R i := Real.sqrt (t i) • L i
  have he (i : ι) : t i * (expectation μ (A i) F - expectation μ W F)^2 =
      covariance μ W (R i) F ^ 2 := by
    have H := covariance_smul μ W (L i) F (Real.sqrt (t i)) 1
    rw [one_smul,mul_one] at H
    unfold R
    rw [H,mul_pow,Real.sq_sqrt (ht i),show L i = _ from rfl,
      covariance_likelihood μ W _ hW (hA i)]
  simp_rw [he]
  apply sum_covariance_sq_le μ W hW F R (by positivity)
  intro i
  rw [← add_sum_erase _ _ (mem_univ i)]
  apply add_le_add
  · rw [abs_of_nonneg (covariance_self_nonneg μ W _ hW)]
    unfold R
    rw [covariance_smul,Real.mul_self_sqrt (ht i), covariance, hm,one_mul]
    exact (mul_le_mul_of_nonneg_left (sub_le_self _ zero_le_one) (ht i)).trans (hdiag i)
  · refine le_trans ?_ (mul_le_mul_of_nonneg_left (hrow i) hb)
    rw [mul_sum]
    apply sum_le_sum
    intro j _
    unfold R
    rw [covariance_smul, abs_mul, abs_of_nonneg (by positivity :
      0 ≤ Real.sqrt (t i) * Real.sqrt (t j)),covariance,hm,hm,one_mul]
    apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
    exact (mul_le_mul (Real.sqrt_le_sqrt (hB i)) (Real.sqrt_le_sqrt (hB j))
      (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)).trans_eq (Real.mul_self_sqrt hb)

end Likelihood

section Rotation

theorem rho_second {s : ℝ} (hs : 0 ≤ s) (m : ℍ) (hm : ‖m‖ ≤ 1) (q x : SU2)
    (hq : s * ‖quaternion q - 1‖ ^ 2 ≤ 1) :
    rho s m (q*x) * rho s m (q*x) ≤
      Real.exp 1 * (rho s m x * rho s m (q*(q*x))) := by
  have he : quaternion (q*x) - quaternion x -
      (quaternion (q*(q*x)) - quaternion (q*x)) =
      -((quaternion q - 1)^2 * quaternion x) := by
    simp only [quaternion_mul]
    noncomm_ring
  have hn := real_inner_le_norm
    (quaternion (q*x) - quaternion x - (quaternion (q*(q*x)) - quaternion (q*x))) m
  rw [inner_sub_left,inner_sub_left,inner_sub_left,he,norm_neg,norm_mul,
    norm_quaternion,mul_one,norm_pow] at hn
  have hl := mul_le_mul_of_nonneg_left (hn.trans
    (mul_le_of_le_one_right (sq_nonneg _) hm)) hs
  simp only [rho,weight,ContinuousMap.coe_mk,pairing,div_mul_div_comm, ← Real.exp_add]
  rw [← mul_div_assoc, ← Real.exp_add]
  apply div_le_div_of_nonneg_right _ (mul_self_nonneg _)
  apply Real.exp_le_exp.mpr
  linarith

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- Rotate one retained link. -/
def turn (i : ι) (q : SU2) (v : ι → SU2) := Pi.mulSingle i q * v

omit [Fintype ι] in
@[simp] theorem turn_self (i : ι) (q : SU2) (v : ι → SU2) :
    turn i q v i = q * v i := by simp [turn]

omit [Fintype ι] in
theorem turn_other {i j : ι} (h : j ≠ i) (q : SU2) (v : ι → SU2) :
    turn i q v j = v j := by simp [turn, h]

theorem density_cross (s : ℝ) (m : ι → ℍ) (v : ι → SU2)
    {i j : ι} (hne : i ≠ j) (q a : SU2) :
    productDensity s m (turn i q v) * productDensity s m (turn j a v) =
      productDensity s m v * productDensity s m (turn j a (turn i q v)) := by
  simp only [productDensity, ← prod_mul_distrib]
  apply prod_congr rfl
  intro k _
  by_cases hk : k = i
  · subst k
    rw [turn_other hne, turn_other hne, mul_comm]
  · by_cases hj : k = j
    · subst k
      simp only [turn_self, turn_other hk]
    · simp only [turn_other hj, turn_other hk]

theorem density_second {s : ℝ} (hs : 0 ≤ s) (m : ι → ℍ) (v : ι → SU2)
    (i : ι) (hm : ‖m i‖ ≤ 1) (q : SU2) (hq : s * ‖quaternion q - 1‖ ^ 2 ≤ 1) :
    productDensity s m (turn i q v) * productDensity s m (turn i q v) ≤ Real.exp 1 *
      (productDensity s m v * productDensity s m (turn i q (turn i q v))) := by
  have hd (a : SU2) (w : ι → SU2) :
      productDensity s m (turn i a w) = rho s (m i) (a * w i) *
        ∏ j ∈ univ.erase i, rho s (m j) (w j) := by
    unfold productDensity
    rw [← mul_prod_erase _ _ (mem_univ i), turn_self]
    refine congrArg (rho s (m i) (a * w i) * ·) ?_
    exact prod_congr rfl fun j hj ↦ by rw [turn_other (mem_erase.mp hj).1]
  let R := ∏ j ∈ univ.erase i, rho s (m j) (v j)
  have he : productDensity s m v = rho s (m i) (v i) * R :=
    (mul_prod_erase _ _ (mem_univ i)).symm
  have he' : productDensity s m (turn i q (turn i q v)) = rho s (m i) (q*(q*v i)) * R := by
    rw [hd,turn_self]
    refine congrArg (rho s (m i) (q*(q*v i)) * ·) ?_
    exact prod_congr rfl fun j hj ↦ by rw [turn_other (mem_erase.mp hj).1]
  rw [he, he', hd]
  linarith only [mul_le_mul_of_nonneg_right (rho_second hs (m i) hm q (v i) hq)
    (sq_nonneg R)]

end Rotation

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- Comparison with an arbitrary single-link replacement. -/
def LinkBound (G : C(ι → SU2,ℝ)) (B : ℝ) :=
  ∀ (v : ι → SU2) (i : ι) (a : SU2), G (turn i a v) ≤ B * G v

/-- Absolute off-diagonal row of the measured cross ratios. -/
def CrossBound (G : C(ι → SU2,ℝ)) (r : ℝ) :=
  ∀ (v q : ι → SU2) (i : ι),
    ∑ j ∈ univ.erase i, |G v * G (turn j (q j) (turn i (q i) v)) /
      (G (turn i (q i) v) * G (turn j (q j) v)) - 1| ≤ r

omit [Fintype ι] in
lemma turn_mul (i : ι) (a b : SU2) (v : ι → SU2) :
    turn i a (turn i b v) = turn i (a*b) v := by
  ext1 j
  by_cases h : j = i
  · subst j
    simp [mul_assoc]
  · simp [turn_other h]

omit [Fintype ι] in
lemma LinkBound.pair {G : C(ι → SU2,ℝ)} {B : ℝ} (h : LinkBound G B)
    (v : ι → SU2) (i : ι) (a b : SU2) : G (turn i a v) ≤ B * G (turn i b v) := by
  simpa only [turn_mul, inv_mul_cancel_right] using h (turn i b v) i (a*b⁻¹)

section Posterior

variable {X : Type} [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ]

/-- Conditional output mark under the fully normalized kernel. -/
abbrev prediction (s : ℝ) (Q : C(X,ι → ℍ)) (W : C(X,ℝ)) (hW : ∀ x, 0 < W x)
    (F : C(X,ℝ)) := WilsonKernelTransport.projectLinear μ volume (outputKernel s Q) W hW F

/-- Pointwise variance of the discarded part of the mark. -/
abbrev discarded (s : ℝ) (Q : C(X,ι → ℍ)) (W : C(X,ℝ)) (hW : ∀ x, 0 < W x)
    (F : C(X,ℝ)) := WilsonKernelTransport.remainder μ volume (outputKernel s Q) W hW F F

/-- The measured changes of the projected mark are paid by one
conditional variance, including weights for arbitrary other rotations. -/
theorem short_changes {s : ℝ} (hs : 0 ≤ s)
    (Q : C(X,ι → ℍ)) (hQ : ∀ x i, ‖Q x i‖ ≤ 1) (W : C(X,ℝ)) (hW : ∀ x, 0 < W x)
    {B r : ℝ} (hb : 0 ≤ B) (hr : 0 ≤ r)
    (hB : LinkBound (generatedWeight μ s Q W) B)
    (hc : CrossBound (generatedWeight μ s Q W) r)
    (F : C(X,ℝ)) (v q b : ι → SU2)
    (hq : ∀ i, s * ‖quaternion (q i) - 1‖ ^ 2 ≤ 1) :
    ∑ i, (generatedWeight μ s Q W (turn i (b i) v) / generatedWeight μ s Q W v) *
      (prediction μ s Q W hW F (turn i (q i) v) - prediction μ s Q W hW F v)^2 ≤
      (Real.exp 1 * B^2 + B*r) * discarded μ s Q W hW F v := by
  let G := generatedWeight μ s Q W
  let W' := (jointDensity s Q W).curry
  have hw (z : ι → SU2) : ∀ x, 0 < W' z x := fun x ↦ jointDensity_pos s Q W hW (z,x)
  have hg (z : ι → SU2) : 0 < G z := partition_pos μ (W' z) (hw z)
  let a i := turn i (q i) v
  let t i := G (turn i (b i) v) / G v
  have ht (i : ι) : 0 ≤ t i := (div_pos (hg _) (hg _)).le
  have ht' (i : ι) : t i ≤ B := (div_le_iff₀ (hg _)).mpr (hB v i (b i))
  refine weighted_changes μ (W' v) (hw v) (fun i ↦ W' (a i))
    (fun i ↦ hw (a i)) t ht hb ht' (d := Real.exp 1 * B^2) (by positivity) hr ?_ ?_ F
  · intro i
    let z := turn i (q i) (a i)
    have h (x : X) : W' (a i) x * W' (a i) x ≤ Real.exp 1 * (W' v x * W' z x) := by
      change W x * productDensity s (Q x) (a i) * (W x * productDensity s (Q x) (a i)) ≤
        Real.exp 1 * (W x * productDensity s (Q x) v * (W x * productDensity s (Q x) z))
      unfold z a
      linarith only [mul_le_mul_of_nonneg_left
        (density_second hs (Q x) v i (hQ x i) (q i) (hq i)) (sq_nonneg (W x))]
    refine (mul_le_mul_of_nonneg_left
      (likelihood_moment_le μ _ _ _ _ (hw _) (hw _) (hw _) h) (ht i)).trans ?_
    change G (turn i (b i) v) / G v *
      (Real.exp 1 * (G v * G z / (G (a i) * G (a i)))) ≤ Real.exp 1 * B^2
    have hu := hg v
    have hx := hg (a i)
    have hl : G (turn i (b i) v) * G z ≤ (B * G (a i)) * (B * G (a i)) :=
      mul_le_mul (hB.pair v i (b i) (q i)) (hB (a i) i (q i)) (hg z).le
        (mul_nonneg hb hx.le)
    field_simp
    linarith
  · intro i
    refine le_trans (sum_le_sum fun j hj ↦ ?_) (hc v q i)
    have hne := (mem_erase.mp hj).1.symm
    have h (x : X) : W' (a i) x * W' (a j) x = W' v x * W' (turn j (q j) (a i)) x := by
      change W x * productDensity s (Q x) (a i) * (W x * productDensity s (Q x) (a j)) =
        W x * productDensity s (Q x) v * (W x * productDensity s (Q x) (turn j (q j) (a i)))
      unfold a
      rw [mul_mul_mul_comm, density_cross _ _ _ hne,mul_mul_mul_comm (W x) (W x)]
    rw [likelihood_cross μ _ _ _ _ (hw _) h]
    exact le_rfl

end Posterior

end Mettapedia.QuantumTheory.YangMills.WilsonOutputComparison
