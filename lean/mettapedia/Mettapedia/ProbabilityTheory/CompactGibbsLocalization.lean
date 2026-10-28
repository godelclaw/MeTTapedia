import Mettapedia.ProbabilityTheory.LocalConvexity
import Mettapedia.ProbabilityTheory.ExponentialTiltEntropy
import Mettapedia.ProbabilityTheory.LogConcave
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.LinearAlgebra.Determinant

/-!
# Local Gibbs estimates by coordinatewise inward compression

The exact Jacobian of an inward affine compression controls the Gibbs
score on a compact domain. This retains the boundary contribution as an
inequality, without an assumed zero flux. The trace of the coordinate
weights, rather than the total dimension, is the resulting budget.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
noncomputable section
open Finset Set Filter MeasureTheory
open scoped Classical Topology ContDiff

namespace Mettapedia.ProbabilityTheory.CompactGibbsLocalization

variable {ι : Type*} [Fintype ι]

def diagonal (a : ι → ℝ) : (ι → ℝ) →L[ℝ] (ι → ℝ) :=
  ContinuousLinearMap.pi (fun i => a i • ContinuousLinearMap.proj i)

omit [Fintype ι] in
@[simp] lemma diagonal_apply (a x : ι → ℝ) (i : ι) : diagonal a x i = a i * x i := rfl

lemma diagonal_det (a : ι → ℝ) : (diagonal a).toLinearMap.det = ∏ i, a i := by
  rw [← LinearMap.det_toMatrix']
  have he : LinearMap.toMatrix' (diagonal a).toLinearMap = Matrix.diagonal a := by
    ext i k
    simp only [LinearMap.toMatrix'_apply, ContinuousLinearMap.coe_coe, diagonal_apply,
      Pi.single_apply, Matrix.diagonal_apply]
    split_ifs <;> simp_all
  rw [he, Matrix.det_diagonal]

def compress (b w : ι → ℝ) (t : ℝ) (x : ι → ℝ) : ι → ℝ :=
  fun i => b i + (1 - t * w i) * (x i - b i)

def compressionJacobian (w : ι → ℝ) (t : ℝ) : ℝ := ∏ i, (1 - t * w i)

omit [Fintype ι] in
@[simp] lemma compress_zero (b w x : ι → ℝ) : compress b w 0 x = x := by
  ext i
  simp only [compress, zero_mul, sub_zero, one_mul, add_sub_cancel]

@[simp] lemma compressionJacobian_zero (w : ι → ℝ) : compressionJacobian w 0 = 1 := by
  simp [compressionJacobian]

omit [Fintype ι] in
lemma compress_eq (b w : ι → ℝ) (t : ℝ) :
    compress b w t = (fun x => b + diagonal (fun i => 1 - t * w i) (x - b)) := by
  funext x i
  rfl

lemma hasFDerivAt_compress (b w : ι → ℝ) (t : ℝ) (x : ι → ℝ) :
    HasFDerivAt (compress b w t) (diagonal (fun i => 1 - t * w i)) x := by
  have hd := (diagonal (fun i => 1 - t * w i)).hasFDerivAt (x := x - b)
  have hx := (hasFDerivAt_id (𝕜 := ℝ) x).sub_const b
  simpa only [compress_eq, ContinuousLinearMap.comp_id, Function.comp_apply, id_eq] using
    (hd.comp x hx).const_add b

omit [Fintype ι] in
lemma compress_injective (b w : ι → ℝ) {t : ℝ}
    (h : ∀ i, 1 - t * w i ≠ 0) : Function.Injective (compress b w t) := by
  intro x y hxy
  funext i
  have hi := congrArg (fun z : ι → ℝ => z i) hxy
  dsimp only [compress] at hi
  have hh : (1 - t * w i) * (x i - b i) = (1 - t * w i) * (y i - b i) := by
    linarith only [hi]
  have hc := mul_left_cancel₀ (h i) hh
  linarith only [hc]

omit [Fintype ι] in
lemma compression_factor_pos {w : ι → ℝ} (_hw : ∀ i, 0 ≤ w i) (hw1 : ∀ i, w i ≤ 1)
    {t : ℝ} (ht : 0 ≤ t) (ht2 : t < 1 / 2) (i : ι) : 0 < 1 - t * w i := by
  have h := mul_le_mul_of_nonneg_left (hw1 i) ht
  nlinarith only [h, ht2]

lemma compression_integral_le (K : Set (ι → ℝ)) (hK : IsCompact K)
    (H : (ι → ℝ) → ℝ) (hH : ContinuousOn H K) (b w : ι → ℝ)
    {t : ℝ} (ht : 0 ≤ t) (ht2 : t < 1 / 2)
    (hw : ∀ i, 0 ≤ w i) (hw1 : ∀ i, w i ≤ 1)
    (hinto : compress b w t '' K ⊆ K) :
    compressionJacobian w t * (∫ x in K, Real.exp (-H (compress b w t x))) ≤
      ∫ x in K, Real.exp (-H x) := by
  have hc (i : ι) : 0 < 1 - t * w i := compression_factor_pos hw hw1 ht ht2 i
  have hJ : 0 ≤ compressionJacobian w t := prod_nonneg (fun i _ => (hc i).le)
  have hchange := integral_image_eq_integral_abs_det_fderiv_smul volume hK.measurableSet
    (fun x (_ : x ∈ K) => (hasFDerivAt_compress b w t x).hasFDerivWithinAt)
    (compress_injective b w (fun i => (hc i).ne')).injOn (fun x => Real.exp (-H x))
  simp only [diagonal_det, smul_eq_mul, integral_const_mul] at hchange
  change (∫ x in compress b w t '' K, Real.exp (-H x)) =
    |compressionJacobian w t| * (∫ x in K, Real.exp (-H (compress b w t x))) at hchange
  rw [abs_of_nonneg hJ] at hchange
  rw [← hchange]
  apply setIntegral_mono_set ((hH.neg.rexp).integrableOn_compact hK)
    (Eventually.of_forall fun x => (Real.exp_pos _).le)
  exact Eventually.of_forall fun x hx => hinto hx

def radialDirection (b w x : ι → ℝ) : ι → ℝ := fun i => w i * (x i - b i)

lemma hasDerivAt_compressionJacobian (w : ι → ℝ) :
    HasDerivAt (compressionJacobian w) (-(∑ i, w i)) 0 := by
  have h (i : ι) : HasDerivAt (fun t : ℝ => 1 - t * w i) (-w i) 0 := by
    convert! (hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub ((hasDerivAt_id (0 : ℝ)).mul_const (w i)) using 1
    simp only [zero_sub, one_mul]
  have hh := HasDerivAt.fun_finsetProd (u := univ) (fun i _ => h i)
  convert! hh using 1
  simp only [zero_mul, sub_zero, prod_const_one, one_smul, sum_neg_distrib]

omit [Fintype ι] in
lemma hasDerivAt_compress_parameter (b w x : ι → ℝ) :
    HasDerivAt (fun t : ℝ => compress b w t x) (-radialDirection b w x) 0 := by
  apply hasDerivAt_pi.mpr
  intro i
  have h := (((hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub
    ((hasDerivAt_id (0 : ℝ)).mul_const (w i))).mul_const (x i - b i)).const_add (b i)
  simpa only [compress, radialDirection, Pi.neg_apply, one_mul, zero_sub, neg_mul, Pi.sub_apply, id_eq] using h

def compressedWeight (H : (ι → ℝ) → ℝ) (b w : ι → ℝ)
    (p : ℝ × (ι → ℝ)) : ℝ := Real.exp (-H (compress b w p.1 p.2))

lemma contDiff_compressedWeight (H : (ι → ℝ) → ℝ) (hH : ContDiff ℝ 1 H)
    (b w : ι → ℝ) : ContDiff ℝ 1 (compressedWeight H b w) := by
  have hc : ContDiff ℝ 1 (fun p : ℝ × (ι → ℝ) => compress b w p.1 p.2) := by
    apply contDiff_pi.mpr
    intro i
    dsimp only [compress]
    fun_prop
  exact (hH.comp hc).neg.exp

lemma compressedWeight_fderiv_parameter (H : (ι → ℝ) → ℝ) (hH : ContDiff ℝ 1 H)
    (b w x : ι → ℝ) :
    fderiv ℝ (compressedWeight H b w) (0,x) (1,0) =
      fderiv ℝ H x (radialDirection b w x) * Real.exp (-H x) := by
  have hHx : HasFDerivAt H (fderiv ℝ H x) ((fun t => compress b w t x) 0) := by
    simpa only [compress_zero] using (hH.differentiable (by norm_num) x).hasFDerivAt
  have hd := ((hHx.comp_hasDerivAt 0 (hasDerivAt_compress_parameter b w x)).neg).exp
  have hp : HasDerivAt (fun t : ℝ => (t,x)) (1,0) 0 :=
    (hasDerivAt_id 0).prodMk (hasDerivAt_const 0 x)
  have hf := ((contDiff_compressedWeight H hH b w).differentiable (by norm_num) (0,x)).hasFDerivAt
  have hd' : HasDerivAt (fun t : ℝ => compressedWeight H b w (t,x))
      (Real.exp (-H x) * fderiv ℝ H x (radialDirection b w x)) 0 := by
    simpa only [compressedWeight, Function.comp_apply, Pi.neg_apply, compress_zero, map_neg, neg_neg] using hd
  have hh' : HasDerivAt (fun t : ℝ => compressedWeight H b w (t,x))
      (fderiv ℝ (compressedWeight H b w) (0,x) (1,0)) 0 :=
    HasFDerivAt.comp_hasDerivAt (l := compressedWeight H b w)
      (f := fun t : ℝ => (t,x)) (0 : ℝ) hf hp
  have hh := hh'.unique hd'
  exact hh.trans (mul_comm _ _)

/-- Exact weighted score budget on a compact domain preserved by inward
compression. The boundary is retained through the image-domain inequality. -/
theorem integral_radial_score_le (K : Set (ι → ℝ)) (hK : IsCompact K)
    (H : (ι → ℝ) → ℝ) (hH : ContDiff ℝ 1 H) (b w : ι → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hw1 : ∀ i, w i ≤ 1)
    (hinto : ∀ t : ℝ, 0 ≤ t → t < 1 / 2 → compress b w t '' K ⊆ K) :
    (∫ x in K, fderiv ℝ H x (radialDirection b w x) * Real.exp (-H x)) ≤
      (∑ i, w i) * (∫ x in K, Real.exp (-H x)) := by
  let Z (t : ℝ) := ∫ x in K, compressedWeight H b w (t,x)
  let F (t : ℝ) := compressionJacobian w t * Z t
  have hf := contDiff_compressedWeight H hH b w
  have hZ : HasDerivAt Z (∫ x in K, fderiv ℝ H x (radialDirection b w x) * Real.exp (-H x)) 0 := by
    have he := LogConcave.fderiv_integral_compact_apply (compressedWeight H b w) hf (0 : ℝ) 1 hK
    have hc' : HasDerivAt Z (fderiv ℝ Z 0 1) 0 := by
      exact ((LogConcave.contDiff_one_integral_compact (compressedWeight H b w) hf hK).differentiable
        (by norm_num) (0 : ℝ)).hasFDerivAt.hasDerivAt
    change fderiv ℝ Z 0 1 = _ at he
    rw [he] at hc'
    simpa only [compressedWeight_fderiv_parameter H hH b w] using hc'
  have hF := (hasDerivAt_compressionJacobian w).fun_mul hZ
  have hF' : HasDerivAt F
      (-(∑ i, w i) * (∫ x in K, Real.exp (-H x)) +
        (∫ x in K, fderiv ℝ H x (radialDirection b w x) * Real.exp (-H x))) 0 := by
    simpa only [F, Z, compressedWeight, compress_zero, compressionJacobian_zero, one_mul] using hF
  have hm : IsLocalMaxOn F (Ici (0 : ℝ)) 0 := by
    have hs : Iio (1 / 2 : ℝ) ∈ 𝓝[Set.Ici (0 : ℝ)] 0 :=
      mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))
    filter_upwards [self_mem_nhdsWithin, hs] with t ht ht2
    change 0 ≤ t at ht
    change F t ≤ F 0
    simp only [F, Z, compressedWeight, compress_zero, compressionJacobian_zero, one_mul]
    exact compression_integral_le K hK H hH.continuous.continuousOn b w ht ht2 hw hw1 (hinto t ht ht2)
  have ht : (1 : ℝ) ∈ posTangentConeAt (Ici (0 : ℝ)) 0 := by
    have h := sub_mem_posTangentConeAt_of_segment_subset
      ((convex_Ici (0 : ℝ)).segment_subset (by simp : (0 : ℝ) ∈ Set.Ici 0)
        (by norm_num : (1 : ℝ) ∈ Set.Ici 0))
    simpa only [sub_zero] using h
  have h := hm.hasFDerivWithinAt_nonpos hF'.hasFDerivAt.hasFDerivWithinAt ht
  have hh : -(∑ i, w i) * (∫ x in K, Real.exp (-H x)) +
      (∫ x in K, fderiv ℝ H x (radialDirection b w x) * Real.exp (-H x)) ≤ 0 := by
    simpa using h
  linarith only [hh]

def weightedSquare (b w x : ι → ℝ) : ℝ := ∑ i, w i * (x i - b i) ^ 2

lemma radialDirection_add_center (b v w x : ι → ℝ) :
    radialDirection (b+v) w x = radialDirection b w x-diagonal w v := by
  ext i
  simp only [radialDirection,Pi.add_apply,Pi.sub_apply,diagonal_apply]
  ring

lemma radialDirection_sub_center (b v w x : ι → ℝ) :
    radialDirection (b-v) w x = radialDirection b w x+diagonal w v := by
  ext i
  simp only [radialDirection,Pi.add_apply,Pi.sub_apply,diagonal_apply]
  ring

/-- Two admissible shifted compression centers bound an expected directional
score, retaining the radial boundary debit with its exact sign. -/
theorem integral_score_two_centers_le (K : Set (ι → ℝ)) (hK : IsCompact K)
    (H : (ι → ℝ) → ℝ) (hH : ContDiff ℝ 1 H) (b v w : ι → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hw1 : ∀ i, w i ≤ 1)
    (hplus : ∀ t : ℝ, 0 ≤ t → t < 1/2 → compress (b+v) w t '' K ⊆ K)
    (hminus : ∀ t : ℝ, 0 ≤ t → t < 1/2 → compress (b-v) w t '' K ⊆ K) :
    |∫ x in K, fderiv ℝ H x (diagonal w v)*Real.exp (-H x)| ≤
      (∑ i,w i)*(∫ x in K,Real.exp (-H x)) -
        (∫ x in K,fderiv ℝ H x (radialDirection b w x)*Real.exp (-H x)) := by
  have hpc := integral_radial_score_le K hK H hH (b+v) w hw hw1 hplus
  have hmc := integral_radial_score_le K hK H hH (b-v) w hw hw1 hminus
  have hd : Continuous (fderiv ℝ H) := hH.continuous_fderiv (by norm_num)
  have hr : Continuous (fun x : ι → ℝ => radialDirection b w x) := by
    unfold radialDirection
    fun_prop
  have hi : IntegrableOn (fun x => fderiv ℝ H x (radialDirection b w x)*Real.exp (-H x)) K :=
    ((hd.clm_apply hr).mul hH.continuous.neg.rexp).continuousOn.integrableOn_compact hK
  have hj : IntegrableOn (fun x => fderiv ℝ H x (diagonal w v)*Real.exp (-H x)) K :=
    ((hd.clm_apply continuous_const).mul hH.continuous.neg.rexp).continuousOn.integrableOn_compact hK
  simp only [radialDirection_add_center,map_sub,sub_mul,integral_sub hi hj] at hpc
  simp only [radialDirection_sub_center,map_add,add_mul,integral_add hi hj] at hmc
  exact abs_le.mpr ⟨by linarith only [hpc],by linarith only [hmc]⟩

theorem integral_score_two_centers_le_trace (K : Set (ι → ℝ)) (hK : IsCompact K)
    (H : (ι → ℝ) → ℝ) (hH : ContDiff ℝ 1 H) (b v w : ι → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hw1 : ∀ i, w i ≤ 1)
    (hplus : ∀ t : ℝ, 0 ≤ t → t < 1/2 → compress (b+v) w t '' K ⊆ K)
    (hminus : ∀ t : ℝ, 0 ≤ t → t < 1/2 → compress (b-v) w t '' K ⊆ K)
    (hforce : ∀ x ∈ K, 0 ≤ fderiv ℝ H x (radialDirection b w x)) :
    |∫ x in K, fderiv ℝ H x (diagonal w v)*Real.exp (-H x)| ≤
      (∑ i,w i)*(∫ x in K,Real.exp (-H x)) := by
  apply (integral_score_two_centers_le K hK H hH b v w hw hw1 hplus hminus).trans
  apply sub_le_self
  apply integral_nonneg_of_ae
  filter_upwards [ae_restrict_mem hK.measurableSet] with x hx
  exact mul_nonneg (hforce x hx) (Real.exp_pos _).le

lemma continuous_weightedSquare (b w : ι → ℝ) : Continuous (weightedSquare b w) := by
  unfold weightedSquare
  fun_prop

/-- Local radial coercivity gives a normalized moment budget after multiplication
by the actual partition function. No comparison with a reference normalizer is
used. -/
theorem integral_weightedSquare_le (K : Set (ι → ℝ)) (hK : IsCompact K)
    (H : (ι → ℝ) → ℝ) (hH : ContDiff ℝ 1 H) (b w : ι → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hw1 : ∀ i, w i ≤ 1)
    (hinto : ∀ t : ℝ, 0 ≤ t → t < 1 / 2 → compress b w t '' K ⊆ K)
    {κ : ℝ} (hforce : ∀ x ∈ K,
      κ * weightedSquare b w x ≤ fderiv ℝ H x (radialDirection b w x)) :
    κ * (∫ x in K, weightedSquare b w x * Real.exp (-H x)) ≤
      (∑ i, w i) * (∫ x in K, Real.exp (-H x)) := by
  have hi : IntegrableOn (fun x => weightedSquare b w x * Real.exp (-H x)) K :=
    ((continuous_weightedSquare b w).mul hH.continuous.neg.rexp).continuousOn.integrableOn_compact hK
  have hj : IntegrableOn (fun x => fderiv ℝ H x (radialDirection b w x) * Real.exp (-H x)) K := by
    have hh : Continuous (fun x => fderiv ℝ H x (radialDirection b w x)) := by
      apply (hH.continuous_fderiv (by norm_num)).clm_apply
      unfold radialDirection
      fun_prop
    exact (hh.mul hH.continuous.neg.rexp).continuousOn.integrableOn_compact hK
  calc
    _ = ∫ x in K, (κ * weightedSquare b w x) * Real.exp (-H x) := by
      rw [← integral_const_mul]
      congr 1
      funext x
      ring
    _ ≤ ∫ x in K, fderiv ℝ H x (radialDirection b w x) * Real.exp (-H x) := by
      apply integral_mono_ae (by simpa only [mul_assoc] using hi.const_mul κ) hj
      filter_upwards [ae_restrict_mem hK.measurableSet] with x hx
      exact mul_le_mul_of_nonneg_right (hforce x hx) (Real.exp_pos _).le
    _ ≤ _ := integral_radial_score_le K hK H hH b w hw hw1 hinto

theorem normalized_weightedSquare_le (K : Set (ι → ℝ)) (hK : IsCompact K)
    (H : (ι → ℝ) → ℝ) (hH : ContDiff ℝ 1 H) (b w : ι → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hw1 : ∀ i, w i ≤ 1)
    (hinto : ∀ t : ℝ, 0 ≤ t → t < 1 / 2 → compress b w t '' K ⊆ K)
    {κ : ℝ} (hκ : 0 < κ)
    (hforce : ∀ x ∈ K, κ * weightedSquare b w x ≤ fderiv ℝ H x (radialDirection b w x))
    (hZ : 0 < ∫ x in K, Real.exp (-H x)) :
    (∫ x in K, weightedSquare b w x * Real.exp (-H x)) /
      (∫ x in K, Real.exp (-H x)) ≤ (∑ i, w i) / κ := by
  have h := integral_weightedSquare_le K hK H hH b w hw hw1 hinto hforce
  apply (div_le_iff₀ hZ).mpr
  rw [div_mul_eq_mul_div]
  apply (le_div_iff₀ hκ).mpr
  nlinarith only [h]

def selectedSquare (b : ι → ℝ) (T : Finset ι) (x : ι → ℝ) : ℝ :=
  ∑ i ∈ T, (x i - b i) ^ 2

lemma contDiff_selectedSquare (b : ι → ℝ) (T : Finset ι) :
    ContDiff ℝ ⊤ (selectedSquare b T) := by
  unfold selectedSquare
  fun_prop

lemma fderiv_selectedSquare (b : ι → ℝ) (T : Finset ι) (x u : ι → ℝ) :
    fderiv ℝ (selectedSquare b T) x u = ∑ i ∈ T, 2 * (x i - b i) * u i := by
  change fderiv ℝ (fun y : ι → ℝ => ∑ i ∈ T, (y i-b i)^2) x u = _
  have hd := HasFDerivAt.fun_sum (u := T) (fun i _ =>
    (((ContinuousLinearMap.proj i : (ι → ℝ) →L[ℝ] ℝ).hasFDerivAt (x := x)).sub_const (b i)).pow 2)
  have he := congrArg (fun L : (ι → ℝ) →L[ℝ] ℝ => L u) hd.fderiv
  simpa only [selectedSquare, _root_.sum_apply, _root_.smul_apply,
    ContinuousLinearMap.proj_apply, nsmul_eq_mul, smul_eq_mul, Nat.cast_ofNat,
    Nat.reduceSub, pow_one] using he

lemma weighted_selectedSquare_le (b w x : ι → ℝ) (T : Finset ι)
    (hw : ∀ i, 0 ≤ w i) :
    (∑ i ∈ T, w i * (x i - b i) ^ 2) ≤ weightedSquare b w x := by
  exact sum_le_univ_sum_of_nonneg (fun i => mul_nonneg (hw i) (sq_nonneg _))

lemma fderiv_selectedSquare_radial (b w x : ι → ℝ) (T : Finset ι) :
    fderiv ℝ (selectedSquare b T) x (radialDirection b w x) =
      2 * ∑ i ∈ T, w i * (x i - b i) ^ 2 := by
  rw [fderiv_selectedSquare, mul_sum]
  apply sum_congr rfl
  intro i _
  unfold radialDirection
  ring

/-- A positive selected-coordinate quadratic source reduces radial coercivity
by exactly twice its coefficient. The center and inward domain stay fixed. -/
theorem tilted_radial_coercivity (K : Set (ι → ℝ)) (H : (ι → ℝ) → ℝ)
    (hH : ContDiff ℝ 1 H) (b w : ι → ℝ) (T : Finset ι) {κ t : ℝ}
    (ht : 0 ≤ t) (hw : ∀ i, 0 ≤ w i)
    (hforce : ∀ x ∈ K, κ * weightedSquare b w x ≤ fderiv ℝ H x (radialDirection b w x)) :
    ∀ x ∈ K, (κ - 2*t) * weightedSquare b w x ≤
      fderiv ℝ (fun y => H y - t * selectedSquare b T y) x (radialDirection b w x) := by
  intro x hx
  have hD := ((contDiff_selectedSquare b T).of_le
    (by simp : (1 : ℕ∞ω) ≤ ⊤)).differentiable (by norm_num) x
  rw [fderiv_fun_sub (hH.differentiable (by norm_num) x) (hD.const_mul t),
    fderiv_const_mul hD, _root_.sub_apply, _root_.smul_apply,
    smul_eq_mul, fderiv_selectedSquare_radial]
  have h := mul_le_mul_of_nonneg_left (weighted_selectedSquare_le b w x T hw) ht
  nlinarith only [h, hforce x hx]

lemma radial_coercivity_of_hessian (K : Set (ι → ℝ))
    (H : (ι → ℝ) → ℝ) (hH : ContDiff ℝ 2 H) (b w : ι → ℝ)
    (hb : fderiv ℝ H b = 0) {κ : ℝ}
    (hsegment : ∀ x ∈ K, ∀ t ∈ Icc (0 : ℝ) 1, b + t • (x-b) ∈ K)
    (hgap : ∀ y ∈ K, ∀ x ∈ K,
      κ * weightedSquare b w x ≤
        fderiv ℝ (fderiv ℝ H) y (x-b) (radialDirection b w x)) :
    ∀ x ∈ K, κ * weightedSquare b w x ≤ fderiv ℝ H x (radialDirection b w x) := by
  intro x hx
  let f (t : ℝ) := fderiv ℝ H (b + t • (x-b)) (radialDirection b w x)
  have hd (t : ℝ) : HasDerivAt f
      (fderiv ℝ (fderiv ℝ H) (b + t • (x-b)) (x-b) (radialDirection b w x)) t := by
    have hfd : ContDiff ℝ 1 (fderiv ℝ H) := hH.fderiv_right (by norm_num)
    have hdH := hfd.differentiable (by norm_num)
      (b + t • (x-b))
    have hp : HasDerivAt (fun t : ℝ => b + t • (x-b)) (x-b) t := by
      simpa only [id_eq, one_smul] using ((hasDerivAt_id t).smul_const (x-b)).const_add b
    simpa only [f, Function.comp_apply, ContinuousLinearMap.map_zero, add_zero] using
      (hdH.hasFDerivAt.comp_hasDerivAt t hp).clm_apply
        (hasDerivAt_const t (radialDirection b w x))
  have hh := (convex_Icc (0 : ℝ) 1).mul_sub_le_image_sub_of_le_deriv
    (fun t _ => (hd t).continuousAt.continuousWithinAt)
    (fun t _ => (hd t).differentiableAt.differentiableWithinAt)
    (fun t ht => by
      rw [(hd t).deriv]
      exact hgap _ (hsegment x hx t (interior_subset ht)) x hx)
    0 (by simp) 1 (by simp) (by norm_num)
  simpa only [f, one_smul, zero_smul, add_zero, add_sub_cancel, hb,
    _root_.zero_apply, sub_zero, mul_one] using hh

theorem integral_selectedSquare_le (K : Set (ι → ℝ)) (hK : IsCompact K)
    (H : (ι → ℝ) → ℝ) (hH : ContDiff ℝ 1 H) (b : ι → ℝ) (w : ι → ι → ℝ)
    (hw : ∀ o i, 0 ≤ w o i) (hw1 : ∀ o i, w o i ≤ 1) (hself : ∀ o, w o o = 1)
    (hinto : ∀ o t, 0 ≤ t → t < 1 / 2 → compress b (w o) t '' K ⊆ K)
    {κ D : ℝ} (hκ : 0 ≤ κ) (htrace : ∀ o, ∑ i, w o i ≤ D)
    (hforce : ∀ o x, x ∈ K → κ * weightedSquare b (w o) x ≤
      fderiv ℝ H x (radialDirection b (w o) x)) (T : Finset ι) :
    κ * (∫ x in K, selectedSquare b T x * Real.exp (-H x)) ≤
      D * (T.card : ℝ) * (∫ x in K, Real.exp (-H x)) := by
  have hi (i : ι) : IntegrableOn (fun x : ι → ℝ => (x i-b i)^2 * Real.exp (-H x)) K := by
    exact (((((continuous_apply i).sub continuous_const).pow 2).mul
      hH.continuous.neg.rexp).continuousOn).integrableOn_compact hK
  have hpoint (o : ι) :
      κ * (∫ x in K, (x o-b o)^2 * Real.exp (-H x)) ≤
        D * (∫ x in K, Real.exp (-H x)) := by
    have hj : IntegrableOn (fun x => weightedSquare b (w o) x * Real.exp (-H x)) K :=
      ((continuous_weightedSquare b (w o)).mul hH.continuous.neg.rexp).continuousOn.integrableOn_compact hK
    have hm : (∫ x in K, (x o-b o)^2 * Real.exp (-H x)) ≤
        ∫ x in K, weightedSquare b (w o) x * Real.exp (-H x) := by
      apply integral_mono_ae (hi o) hj
      filter_upwards [ae_restrict_mem hK.measurableSet] with x _
      apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
      have hs := single_le_sum (fun i (_ : i ∈ (univ : Finset ι)) =>
        mul_nonneg (hw o i) (sq_nonneg (x i-b i))) (mem_univ o)
      simpa only [weightedSquare, hself, one_mul] using hs
    calc
      _ ≤ κ * (∫ x in K, weightedSquare b (w o) x * Real.exp (-H x)) :=
        mul_le_mul_of_nonneg_left hm hκ
      _ ≤ (∑ i, w o i) * (∫ x in K, Real.exp (-H x)) :=
        integral_weightedSquare_le K hK H hH b (w o) (hw o) (hw1 o) (hinto o) (hforce o)
      _ ≤ _ := mul_le_mul_of_nonneg_right (htrace o) (integral_nonneg (fun _ => (Real.exp_pos _).le))
  calc
    _ = ∑ i ∈ T, κ * (∫ x in K, (x i-b i)^2 * Real.exp (-H x)) := by
      simp only [selectedSquare, sum_mul, integral_finsetSum T (fun i _ => hi i), mul_sum]
    _ ≤ ∑ _i ∈ T, D * (∫ x in K, Real.exp (-H x)) :=
      sum_le_sum (fun i _ => hpoint i)
    _ = _ := by simp only [sum_const, nsmul_eq_mul]; ring

section CompactSources
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [MeasureSpace E] [BorelSpace E] [SecondCountableTopology E]
  [IsLocallyFiniteMeasure (volume : Measure E)]
lemma hasDerivAt_compact_source (K : Set E) (hK : IsCompact K)
    (H F : E → ℝ) (hH : ContDiff ℝ 1 H) (hF : ContDiff ℝ 1 F) (t : ℝ) :
    HasDerivAt (fun u : ℝ => ∫ x in K,Real.exp (-H x+u*F x))
      (∫ x in K,F x*Real.exp (-H x+t*F x)) t := by
  let f (p : ℝ × E) := Real.exp (-H p.2+p.1*F p.2)
  have hf : ContDiff ℝ 1 f :=
    ((hH.comp contDiff_snd).neg.add (contDiff_fst.mul (hF.comp contDiff_snd))).exp
  have hpoint (x : E) : fderiv ℝ f (t,x) (1,0)=F x*Real.exp (-H x+t*F x) := by
    have hd : HasDerivAt (fun u : ℝ => f (u,x)) (F x*Real.exp (-H x+t*F x)) t := by
      simpa only [f,id_eq,one_mul,mul_comm,mul_one] using
        ((((hasDerivAt_id t).mul_const (F x)).const_add (-H x)).exp)
    have hp : HasDerivAt (fun u : ℝ => (u,x)) (1,0) t :=
      (hasDerivAt_id t).prodMk (hasDerivAt_const t x)
    have hh : HasDerivAt (fun u : ℝ => f (u,x)) (fderiv ℝ f (t,x) (1,0)) t :=
      HasFDerivAt.comp_hasDerivAt (l := f) (f := fun u : ℝ => (u,x)) t
        (hf.differentiable (by norm_num) (t,x)).hasFDerivAt hp
    exact hh.unique hd
  have hc : HasDerivAt (fun u : ℝ => ∫ x in K,f (u,x))
      (fderiv ℝ (fun u : ℝ => ∫ x in K,f (u,x)) t 1) t :=
    ((Mettapedia.ProbabilityTheory.LogConcave.contDiff_one_integral_compact f hf hK).differentiable
      (by norm_num) t).hasFDerivAt.hasDerivAt
  rw [Mettapedia.ProbabilityTheory.LogConcave.fderiv_integral_compact_apply f hf t 1 hK] at hc
  simpa only [f,hpoint] using hc
end CompactSources

def sourcePartition (K : Set (ι → ℝ)) (H : (ι → ℝ) → ℝ)
    (b : ι → ℝ) (T : Finset ι) (t : ℝ) : ℝ :=
  ∫ x in K, Real.exp (-H x + t * selectedSquare b T x)

lemma hasDerivAt_sourcePartition (K : Set (ι → ℝ)) (hK : IsCompact K)
    (H : (ι → ℝ) → ℝ) (hH : ContDiff ℝ 1 H) (b : ι → ℝ) (T : Finset ι) (t : ℝ) :
    HasDerivAt (sourcePartition K H b T)
      (∫ x in K, selectedSquare b T x * Real.exp (-H x + t * selectedSquare b T x)) t := by
  have hS : ContDiff ℝ 1 (selectedSquare b T) := (contDiff_selectedSquare b T).of_le (by simp)
  unfold sourcePartition
  exact hasDerivAt_compact_source K hK H (selectedSquare b T) hH hS t

/-- A rank-sized exponential moment for centered quadratic insertions. Both
partition functions use the same potential and the same compact domain. The
constant `D` is a localized weight trace, not the total dimension. -/
theorem log_sourcePartition_sub_le (K : Set (ι → ℝ)) (hK : IsCompact K)
    (H : (ι → ℝ) → ℝ) (hH : ContDiff ℝ 1 H) (b : ι → ℝ) (w : ι → ι → ℝ)
    (hw : ∀ o i, 0 ≤ w o i) (hw1 : ∀ o i, w o i ≤ 1) (hself : ∀ o, w o o = 1)
    (hinto : ∀ o t, 0 ≤ t → t < 1 / 2 → compress b (w o) t '' K ⊆ K)
    {κ D u : ℝ} (hκ : 0 < κ) (htrace : ∀ o, ∑ i, w o i ≤ D)
    (hforce : ∀ o x, x ∈ K → κ * weightedSquare b (w o) x ≤
      fderiv ℝ H x (radialDirection b (w o) x))
    (hZ0 : 0 < ∫ x in K, Real.exp (-H x)) (T : Finset ι)
    (hu : 0 ≤ u) (huκ : u ≤ κ/4) :
    Real.log (sourcePartition K H b T u) - Real.log (sourcePartition K H b T 0) ≤
      (2 * D * (T.card : ℝ) / κ) * u := by
  let Z := sourcePartition K H b T
  have hS : ContDiff ℝ 1 (selectedSquare b T) := (contDiff_selectedSquare b T).of_le (by simp)
  have hSn (x : ι → ℝ) : 0 ≤ selectedSquare b T x := sum_nonneg (fun _ _ => sq_nonneg _)
  have hJ (t : ℝ) : ContDiff ℝ 1 (fun x => H x-t*selectedSquare b T x) :=
    hH.sub (contDiff_const.mul hS)
  have hZ (t : ℝ) (ht : 0 ≤ t) : 0 < Z t := by
    apply hZ0.trans_le
    change (∫ x in K, Real.exp (-H x)) ≤ ∫ x in K, Real.exp (-H x+t*selectedSquare b T x)
    apply integral_mono_ae (hH.continuous.neg.rexp.continuousOn.integrableOn_compact hK)
      ((hH.continuous.neg.add (continuous_const.mul hS.continuous)).rexp.continuousOn.integrableOn_compact hK)
    filter_upwards [] with x
    change Real.exp (-H x) ≤ Real.exp (-H x+t*selectedSquare b T x)
    exact Real.exp_le_exp.mpr (le_add_of_nonneg_right (mul_nonneg ht (hSn x)))
  have hder (t : ℝ) (ht : t ∈ Icc (0 : ℝ) u) :
      HasDerivAt (fun r => Real.log (Z r))
        ((∫ x in K, selectedSquare b T x * Real.exp (-H x+t*selectedSquare b T x))/Z t) t :=
    (hasDerivAt_sourcePartition K hK H hH b T t).log (hZ t ht.1).ne'
  have hbound (t : ℝ) (ht : t ∈ Icc (0 : ℝ) u) :
      (∫ x in K, selectedSquare b T x * Real.exp (-H x+t*selectedSquare b T x))/Z t ≤
        2 * D * (T.card : ℝ) / κ := by
    have hkt : 0 ≤ κ - 2*t := by linarith only [ht.2, huκ, hκ]
    have hm := integral_selectedSquare_le K hK _ (hJ t) b w hw hw1 hself hinto hkt htrace
      (fun o => tilted_radial_coercivity K H hH b (w o) T ht.1 (hw o) (hforce o)) T
    have he (x : ι → ℝ) : -(H x-t*selectedSquare b T x) = -H x+t*selectedSquare b T x := by ring
    simp only [he] at hm
    have hi : 0 ≤ ∫ x in K, selectedSquare b T x * Real.exp (-H x+t*selectedSquare b T x) :=
      integral_nonneg (fun x => mul_nonneg (hSn x) (Real.exp_pos _).le)
    apply (div_le_iff₀ (hZ t ht.1)).mpr
    rw [div_mul_eq_mul_div]
    apply (le_div_iff₀ hκ).mpr
    change (κ-2*t) * _ ≤ D * (T.card : ℝ) * Z t at hm
    nlinarith only [hm, mul_nonneg hi (by linarith only [ht.2, huκ] : 0 ≤ κ/2-2*t)]
  have h := (convex_Icc (0 : ℝ) u).image_sub_le_mul_sub_of_deriv_le
    (fun t ht => (hder t ht).continuousAt.continuousWithinAt)
    (fun t ht => (hder t (interior_subset ht)).differentiableAt.differentiableWithinAt)
    (fun t ht => by rw [(hder t (interior_subset ht)).deriv]; exact hbound t (interior_subset ht))
    0 ⟨le_rfl,hu⟩ u ⟨hu,le_rfl⟩ hu
  simpa only [Z, sub_zero] using h

section Blocks
variable {δ : Type*} [Fintype δ]

lemma compress_productBalls {r : ℝ} (hr : 0 ≤ r) (b : ι × δ → ℝ)
    (hb : b ∈ LogConcave.productBalls r) (w : ι → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hw1 : ∀ i, w i ≤ 1)
    {t : ℝ} (ht : 0 ≤ t) (ht2 : t < 1/2) :
    compress b (fun p => w p.1) t '' LogConcave.productBalls r ⊆
      LogConcave.productBalls r := by
  rintro _ ⟨x,hx,rfl⟩
  have hb' : LogConcave.blockCoordinates b ∈ Metric.closedBall (0 : ι → EuclideanSpace ℝ δ) r := by
    rwa [← Set.mem_preimage, LogConcave.blockCoordinates_preimage_closedBall hr]
  have hx' : LogConcave.blockCoordinates x ∈ Metric.closedBall (0 : ι → EuclideanSpace ℝ δ) r := by
    rwa [← Set.mem_preimage, LogConcave.blockCoordinates_preimage_closedBall hr]
  have hn (A : ι → EuclideanSpace ℝ δ) (hA : A ∈ Metric.closedBall 0 r) (i : ι) : ‖A i‖ ≤ r :=
    (norm_le_pi_norm A i).trans (by simpa only [Metric.mem_closedBall,dist_zero_right] using hA)
  rw [← LogConcave.blockCoordinates_preimage_closedBall hr]
  simp only [Set.mem_preimage,Metric.mem_closedBall,dist_zero_right]
  apply (pi_norm_le_iff_of_nonneg hr).mpr
  intro i
  have hc : 1-t*w i ∈ Icc (0 : ℝ) 1 := ⟨(compression_factor_pos hw hw1 ht ht2 i).le,
    sub_le_self _ (mul_nonneg ht (hw i))⟩
  have he : LogConcave.blockCoordinates (compress b (fun p => w p.1) t x) i =
      LogConcave.blockCoordinates b i + (1-t*w i) •
        (LogConcave.blockCoordinates x i-LogConcave.blockCoordinates b i) := by
    ext j
    rfl
  rw [he]
  exact LogConcave.norm_affine_segment_le (hn _ hb' i) (hn _ hx' i) hc

lemma selectedSquare_blockCoordinates (b x : ι × δ → ℝ) (T : Finset ι) :
    selectedSquare b (T.product (Finset.univ : Finset δ)) x =
      ∑ i ∈ T, ‖LogConcave.blockCoordinates x i-LogConcave.blockCoordinates b i‖^2 := by
  unfold selectedSquare
  rw [Finset.product_eq_sprod, Finset.sum_product]
  simp only [EuclideanSpace.real_norm_sq_eq, PiLp.sub_apply, LogConcave.blockCoordinates_apply]

lemma weightedSquare_blockCoordinates (b x : ι × δ → ℝ) (w : ι → ℝ) :
    weightedSquare b (fun p => w p.1) x =
      ∑ i, w i * ‖LogConcave.blockCoordinates x i-LogConcave.blockCoordinates b i‖^2 := by
  simp only [weightedSquare, Fintype.sum_prod_type, EuclideanSpace.real_norm_sq_eq,
    PiLp.sub_apply, LogConcave.blockCoordinates_apply, mul_sum]

lemma radialDirection_blockCoordinates (b x : ι × δ → ℝ) (w : ι → ℝ) :
    LogConcave.blockCoordinates (radialDirection b (fun p => w p.1) x) =
      LocalConvexity.scale w (LogConcave.blockCoordinates x-LogConcave.blockCoordinates b) := by
  ext i j
  rfl

lemma squareWeight_mass_blockCoordinates (b x : ι × δ → ℝ) (s : ι → ℝ) :
    weightedSquare b (fun p => (s p.1)^2) x =
      LocalConvexity.mass (LocalConvexity.scale s
        (LogConcave.blockCoordinates x-LogConcave.blockCoordinates b)) := by
  rw [weightedSquare_blockCoordinates b x (fun i => (s i)^2)]
  unfold LocalConvexity.mass LocalConvexity.scale
  apply sum_congr rfl
  intro i _
  simp only [norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,Pi.sub_apply]

lemma diagonal_blockCoordinates (x : ι × δ → ℝ) (w : ι → ℝ) :
    LogConcave.blockCoordinates (diagonal (fun p => w p.1) x) =
      LocalConvexity.scale w (LogConcave.blockCoordinates x) := by
  ext i j
  rfl

/-- The exact score bound on Euclidean product balls. Both shifted centers
are admissible; nonnegative radial response retains the boundary term with
the useful sign. Smoothness is required only near the integration domain. -/
theorem block_integral_score_le {r R : ℝ} (hr : 0 < r) (hrR : r < R)
    (H : (ι → EuclideanSpace ℝ δ) → ℝ)
    (hH : ∀ A, ‖A‖ < R → ContDiffAt ℝ 1 H A)
    (b v : ι → EuclideanSpace ℝ δ) (hbplus : ‖b+v‖ ≤ r) (hbminus : ‖b-v‖ ≤ r)
    (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (hw1 : ∀ i, w i ≤ 1)
    (hforce : ∀ A, ‖A‖ ≤ r → 0 ≤ fderiv ℝ H A (LocalConvexity.scale w (A-b))) :
    |∫ A in Metric.closedBall 0 r,
        fderiv ℝ H A (LocalConvexity.scale w v)*Real.exp (-H A)| ≤
      ((Fintype.card δ : ℝ)*(∑ i,w i)) * (∫ A in Metric.closedBall 0 r,Real.exp (-H A)) := by
  obtain ⟨J,hJ,hJeq⟩ := LogConcave.exists_contDiff_extension_ball H
    (r := (r+R)/2) (R := R) (by linarith) (by linarith) hH
  have heq (A : ι → EuclideanSpace ℝ δ) (hA : ‖A‖ ≤ r) : J =ᶠ[𝓝 A] H :=
    hJeq A (hA.trans_lt (by linarith))
  let e := LogConcave.blockCoordinates (ι := ι) (κ := δ)
  let b₀ := e.symm b
  let v₀ := e.symm v
  let K := LogConcave.productBalls (ι := ι) (κ := δ) r
  let f (x : ι × δ → ℝ) := J (e.toContinuousLinearMap x)
  have hf : ContDiff ℝ 1 f := hJ.comp e.contDiff
  have hnorm (x : ι × δ → ℝ) (hx : x ∈ K) : ‖e x‖ ≤ r := by
    have hh : x ∈ e ⁻¹' Metric.closedBall 0 r := by
      rwa [LogConcave.blockCoordinates_preimage_closedBall hr.le]
    simpa only [Set.mem_preimage,Metric.mem_closedBall,dist_zero_right] using hh
  have hb₀ : b₀+v₀ ∈ K := by
    dsimp only [K]
    rw [← LogConcave.blockCoordinates_preimage_closedBall hr.le]
    change e (b₀+v₀) ∈ Metric.closedBall 0 r
    simpa only [map_add,b₀,v₀,e.apply_symm_apply,Metric.mem_closedBall,dist_zero_right] using hbplus
  have hv₀ : b₀-v₀ ∈ K := by
    dsimp only [K]
    rw [← LogConcave.blockCoordinates_preimage_closedBall hr.le]
    change e (b₀-v₀) ∈ Metric.closedBall 0 r
    simpa only [map_sub,b₀,v₀,e.apply_symm_apply,Metric.mem_closedBall,dist_zero_right] using hbminus
  have hrad (x : ι × δ → ℝ) (hx : x ∈ K) :
      0 ≤ fderiv ℝ f x (radialDirection b₀ (fun p => w p.1) x) := by
    dsimp only [f]
    rw [LogConcave.fderiv_comp_linear_apply J hJ e.toContinuousLinearMap]
    change 0 ≤ fderiv ℝ J (e x)
      (LogConcave.blockCoordinates (radialDirection b₀ (fun p => w p.1) x))
    rw [(heq _ (hnorm x hx)).fderiv_eq,radialDirection_blockCoordinates]
    exact hforce (e x) (hnorm x hx)
  have h := integral_score_two_centers_le_trace K (LogConcave.productBalls_isCompact hr.le) f hf
    b₀ v₀ (fun p => w p.1) (fun p => hw p.1) (fun p => hw1 p.1)
    (fun t ht ht2 => compress_productBalls hr.le (b₀+v₀) hb₀ w hw hw1 ht ht2)
    (fun t ht ht2 => compress_productBalls hr.le (b₀-v₀) hv₀ w hw hw1 ht ht2) hrad
  have hscore : (∫ x in K,fderiv ℝ f x (diagonal (fun p => w p.1) v₀)*Real.exp (-f x)) =
      ∫ A in Metric.closedBall 0 r,fderiv ℝ H A (LocalConvexity.scale w v)*Real.exp (-H A) := by
    calc
      _ = ∫ x in LogConcave.productBalls r,
          fderiv ℝ H (e x) (LocalConvexity.scale w v)*Real.exp (-H (e x)) := by
        apply setIntegral_congr_fun (LogConcave.productBalls_isCompact hr.le).measurableSet
        intro x hx
        dsimp only [f]
        rw [LogConcave.fderiv_comp_linear_apply J hJ e.toContinuousLinearMap]
        change fderiv ℝ J (e x) (LogConcave.blockCoordinates (diagonal (fun p => w p.1) v₀)) *
          Real.exp (-J (e x)) = _
        rw [diagonal_blockCoordinates,(heq _ (hnorm x hx)).fderiv_eq,
          (heq _ (hnorm x hx)).self_of_nhds]
        rfl
      _ = _ := LogConcave.integral_blockCoordinates
        (fun A : ι → EuclideanSpace ℝ δ =>
          fderiv ℝ H A (LocalConvexity.scale w v)*Real.exp (-H A)) hr.le
  have hZ : (∫ x in K,Real.exp (-f x)) = ∫ A in Metric.closedBall 0 r,Real.exp (-H A) := by
    calc
      _ = ∫ x in LogConcave.productBalls r,Real.exp (-H (e x)) := by
        apply setIntegral_congr_fun (LogConcave.productBalls_isCompact hr.le).measurableSet
        intro x hx
        dsimp only [f]
        change Real.exp (-J (e x)) = Real.exp (-H (e x))
        rw [(heq _ (hnorm x hx)).self_of_nhds]
      _ = _ := LogConcave.integral_blockCoordinates
        (fun A : ι → EuclideanSpace ℝ δ => Real.exp (-H A)) hr.le
  rw [hscore,hZ] at h
  simpa only [Fintype.sum_prod_type,sum_const,nsmul_eq_mul,card_univ,← mul_sum] using h

/-- Product-ball version with Euclidean blocks. Smoothness is needed only near
the actual integration domain. The stationary center can differ from zero. -/
theorem block_log_source_le {r R : ℝ} (hr : 0 < r) (hrR : r < R)
    (H : (ι → EuclideanSpace ℝ δ) → ℝ)
    (hH : ∀ A, ‖A‖ < R → ContDiffAt ℝ 2 H A)
    (b : ι → EuclideanSpace ℝ δ) (hb : ‖b‖ ≤ r) (hstation : fderiv ℝ H b = 0)
    (s : ι → ι → ℝ) (hs : ∀ o i, 0 ≤ s o i) (hs1 : ∀ o i, s o i ≤ 1)
    (hself : ∀ o, s o o = 1) {κ W u : ℝ} (hκ : 0 < κ)
    (htrace : ∀ o, ∑ i, (s o i)^2 ≤ W)
    (hgap : ∀ o A, ‖A‖ ≤ r → ∀ v,
      κ * LocalConvexity.mass (LocalConvexity.scale (s o) v) ≤
        fderiv ℝ (fderiv ℝ H) A v (LocalConvexity.scale (fun i => (s o i)^2) v))
    (T : Finset ι) (hu : 0 ≤ u) (huκ : u ≤ κ/4) :
    Real.log (∫ A in Metric.closedBall 0 r,
        Real.exp (-H A + u * ∑ i ∈ T, ‖A i-b i‖^2)) -
      Real.log (∫ A in Metric.closedBall 0 r, Real.exp (-H A)) ≤
        (2 * (Fintype.card δ : ℝ)^2 * W / κ) * u * (T.card : ℝ) := by
  obtain ⟨J,hJ,hJeq⟩ := LogConcave.exists_contDiff_extension_ball H
    (r := (r+R)/2) (R := R) (by linarith) (by linarith) hH
  have heq (A : ι → EuclideanSpace ℝ δ) (hA : ‖A‖ ≤ r) : J =ᶠ[𝓝 A] H :=
    hJeq A (hA.trans_lt (by linarith))
  let e := LogConcave.blockCoordinates (ι := ι) (κ := δ)
  let b₀ := e.symm b
  let K := LogConcave.productBalls (ι := ι) (κ := δ) r
  let f (x : ι × δ → ℝ) := J (e.toContinuousLinearMap x)
  let w (o i : ι × δ) := (s o.1 i.1)^2
  have hf : ContDiff ℝ 2 f := hJ.comp e.contDiff
  have hnorm (x : ι × δ → ℝ) (hx : x ∈ K) : ‖e x‖ ≤ r := by
    have hh : x ∈ e ⁻¹' Metric.closedBall 0 r := by
      rwa [LogConcave.blockCoordinates_preimage_closedBall hr.le]
    simpa only [Set.mem_preimage,Metric.mem_closedBall,dist_zero_right] using hh
  have hb₀ : b₀ ∈ K := by
    dsimp only [K]
    rw [← LogConcave.blockCoordinates_preimage_closedBall hr.le]
    change e b₀ ∈ Metric.closedBall 0 r
    simpa only [b₀,e.apply_symm_apply,Metric.mem_closedBall,dist_zero_right] using hb
  have hstat : fderiv ℝ f b₀ = 0 := by
    apply ContinuousLinearMap.ext
    intro v
    dsimp only [f]
    rw [LogConcave.fderiv_comp_linear_apply J (hJ.of_le (by norm_num)) e.toContinuousLinearMap]
    change fderiv ℝ J (e b₀) (e v) = 0
    rw [show e b₀=b from e.apply_symm_apply b, (heq b hb).fderiv_eq, hstation]
    rfl
  have hconv : Convex ℝ K := by
    dsimp only [K]
    rw [← LogConcave.blockCoordinates_preimage_closedBall hr.le]
    exact (convex_closedBall (0 : ι → EuclideanSpace ℝ δ) r).linear_preimage e.toLinearMap
  have hw (o i : ι × δ) : 0 ≤ w o i := sq_nonneg _
  have hw1 (o i : ι × δ) : w o i ≤ 1 := by
    dsimp only [w]
    nlinarith only [hs o.1 i.1,hs1 o.1 i.1]
  have hinto (o : ι × δ) (t : ℝ) (ht : 0 ≤ t) (ht2 : t < 1/2) :
      compress b₀ (w o) t '' K ⊆ K :=
    compress_productBalls hr.le b₀ hb₀ (fun i => (s o.1 i)^2)
      (fun i => sq_nonneg _) (fun i => hw1 o (i,o.2)) ht ht2
  have hwt (o : ι × δ) : ∑ i, w o i ≤ (Fintype.card δ : ℝ)*W := by
    simp only [w,Fintype.sum_prod_type,sum_const,nsmul_eq_mul,← mul_sum]
    exact mul_le_mul_of_nonneg_left (htrace o.1) (Nat.cast_nonneg _)
  have hforce (o : ι × δ) : ∀ x ∈ K,
      κ * weightedSquare b₀ (w o) x ≤ fderiv ℝ f x (radialDirection b₀ (w o) x) := by
    apply radial_coercivity_of_hessian K f hf b₀ (w o) hstat
      (fun x hx t ht => hconv.add_smul_sub_mem hb₀ hx ht)
    intro y hy x _
    change κ * weightedSquare b₀ (fun p => (s o.1 p.1)^2) x ≤ _
    dsimp only [f,w]
    rw [squareWeight_mass_blockCoordinates b₀ x (s o.1),
      LogConcave.hessian_comp_linear_apply J hJ e.toContinuousLinearMap]
    change κ * LocalConvexity.mass (LocalConvexity.scale (s o.1) (e x-e b₀)) ≤
      fderiv ℝ (fderiv ℝ J) (e y) (e (x-b₀))
        (LogConcave.blockCoordinates (radialDirection b₀ (fun i => (s o.1 i.1)^2) x))
    rw [(heq _ (hnorm y hy)).fderiv.fderiv_eq,
      radialDirection_blockCoordinates b₀ x (fun i => (s o.1 i)^2),map_sub]
    exact hgap o.1 (e y) (hnorm y hy) _
  have h := log_sourcePartition_sub_le K (LogConcave.productBalls_isCompact hr.le) f
    (hf.of_le (by norm_num)) b₀ w hw hw1 (fun o => by simp only [w,hself,one_pow])
    hinto hκ hwt (fun o => hforce o)
    (LogConcave.productBalls_partition_pos hr f hf.continuous) (T.product (Finset.univ : Finset δ)) hu huκ
  have he (t : ℝ) : sourcePartition K f b₀ (T.product (Finset.univ : Finset δ)) t =
      ∫ A in Metric.closedBall 0 r, Real.exp (-H A+t*∑ i ∈ T,‖A i-b i‖^2) := by
    unfold sourcePartition
    simp only [selectedSquare_blockCoordinates]
    change (∫ x in LogConcave.productBalls r,
      (fun A : ι → EuclideanSpace ℝ δ => Real.exp (-J A+t*∑ i ∈ T,‖A i-b i‖^2)) (e x)) = _
    dsimp only [e]
    rw [LogConcave.integral_blockCoordinates
      (fun A : ι → EuclideanSpace ℝ δ => Real.exp (-J A+t*∑ i ∈ T,‖A i-b i‖^2)) hr.le]
    apply setIntegral_congr_fun measurableSet_closedBall
    intro A hA
    dsimp only
    rw [(heq A (by simpa only [Metric.mem_closedBall,dist_zero_right] using hA)).self_of_nhds]
  rw [he u,he 0] at h
  simp only [zero_mul,add_zero,Finset.product_eq_sprod,Finset.card_product,Finset.card_univ,Nat.cast_mul] at h
  convert! h using 1
  ring

/-- Selected centered second moments follow from the same weighted
coercivity as the local quadratic source bound. The dimension in the
constant is the block dimension, not the number of blocks. -/
theorem block_second_moment_le {r R : ℝ} (hr : 0 < r) (hrR : r < R)
    (H : (ι → EuclideanSpace ℝ δ) → ℝ)
    (hH : ∀ A, ‖A‖ < R → ContDiffAt ℝ 2 H A)
    (b : ι → EuclideanSpace ℝ δ) (hb : ‖b‖ ≤ r) (hstation : fderiv ℝ H b = 0)
    (s : ι → ι → ℝ) (hs : ∀ o i,0 ≤ s o i) (hs1 : ∀ o i,s o i ≤ 1)
    (hself : ∀ o,s o o=1) {κ W : ℝ} (hκ : 0 < κ)
    (htrace : ∀ o,∑ i,(s o i)^2 ≤ W)
    (hgap : ∀ o A,‖A‖ ≤ r → ∀ v,
      κ*LocalConvexity.mass (LocalConvexity.scale (s o) v) ≤
        fderiv ℝ (fderiv ℝ H) A v (LocalConvexity.scale (fun i => (s o i)^2) v))
    (T : Finset ι) :
    (∫ A in Metric.closedBall 0 r,(∑ i ∈ T,‖A i-b i‖^2)*Real.exp (-H A)) /
      (∫ A in Metric.closedBall 0 r,Real.exp (-H A)) ≤
        (2*(Fintype.card δ : ℝ)^2*W/κ)*(T.card : ℝ) := by
  let K := Metric.closedBall (0 : ι → EuclideanSpace ℝ δ) r
  let F (A : ι → EuclideanSpace ℝ δ) := ∑ i ∈ T,‖A i-b i‖^2
  let u := κ/4
  let μ := (volume.restrict K).tilted (fun A => -H A)
  have hK : IsCompact K := isCompact_closedBall _ _
  have hprob : IsProbabilityMeasure μ := by
    dsimp only [μ,K]
    rw [LogConcave.volume_restrict_closedBall_eq_ball _ hr.ne']
    apply LogConcave.ball_tilted_probability _ hr
    intro A hA
    exact (hH A ((by simpa only [Metric.mem_closedBall,dist_zero_right] using hA : ‖A‖ ≤ r).trans_lt hrR)).continuousAt.continuousWithinAt
  have : IsProbabilityMeasure μ := hprob
  have hZ : 0 < ∫ A in K,Real.exp (-H A) :=
    LogConcave.integral_exp_pos_of_tilted_probability _ (fun A => -H A)
  have hF : Continuous F := by unfold F;fun_prop
  have hi : Integrable F μ :=
    (LogConcave.memLp_tilted_compact volume (fun A => -H A) F hF hK 1).integrable le_rfl
  have he : Integrable (fun A => Real.exp (u*F A)) μ :=
    (LogConcave.memLp_tilted_compact volume (fun A => -H A) _
      (continuous_const.mul hF).rexp hK 1).integrable le_rfl
  have hN : (∫ A,Real.exp (u*F A) ∂μ)=
      (∫ A in K,Real.exp (-H A+u*F A))/(∫ A in K,Real.exp (-H A)) := by
    rw [LogConcave.integral_tilted_neg]
    congr 1
    apply setIntegral_congr_fun hK.measurableSet
    intro A _
    dsimp only
    rw [←Real.exp_add]
    congr 1
    ring
  have hNp : 0 < ∫ A in K,Real.exp (-H A+u*F A) := by
    have hh := mul_pos (integral_exp_pos he) hZ
    simpa only [hN,div_mul_cancel₀ _ hZ.ne'] using hh
  have hm := ExponentialTiltEntropy.mean_le_log_integral_exp μ (fun A => u*F A) (hi.const_mul u) he
  rw [integral_const_mul,hN,Real.log_div hNp.ne' hZ.ne'] at hm
  have hh := block_log_source_le hr hrR H hH b hb hstation s hs hs1 hself hκ htrace hgap T
    (div_nonneg hκ.le (by norm_num : (0:ℝ) ≤ 4)) (le_refl (κ/4))
  have hmean : (∫ A,F A ∂μ) ≤ (2*(Fintype.card δ : ℝ)^2*W/κ)*(T.card : ℝ) := by
    apply (mul_le_mul_iff_right₀ (div_pos hκ (by norm_num : (0:ℝ)<4))).mp
    exact (hm.trans hh).trans_eq (by ring)
  rw [LogConcave.integral_tilted_neg] at hmean
  exact hmean
/-- The true normalized score has a counting-sum dual bound on a finite
product of balls. Inward compression retains the boundary contribution;
no vanishing-boundary-flux hypothesis is used. -/
theorem block_normalized_score_le {r R : ℝ} (hr : 0 < r) (hrR : r < R)
    (H : (ι → EuclideanSpace ℝ δ) → ℝ)
    (hH : ∀ A,‖A‖ < R → ContDiffAt ℝ 1 H A)
    (b : ι → EuclideanSpace ℝ δ) (hb : ‖b‖ ≤ r/2)
    (s : ι → ι → ℝ) (hs : ∀ o i,0 ≤ s o i) (hs1 : ∀ o i,s o i ≤ 1)
    (hself : ∀ o,s o o=1) {W : ℝ}
    (htrace : ∀ o,∑ i,(s o i)^2 ≤ W)
    (hforce : ∀ o A,‖A‖ ≤ r →
      0 ≤ fderiv ℝ H A (LocalConvexity.scale (fun i => (s o i)^2) (A-b)))
    (hZ : 0 < ∫ A in Metric.closedBall 0 r,Real.exp (-H A))
    (C : ι → EuclideanSpace ℝ δ) :
    |∫ A in Metric.closedBall 0 r,fderiv ℝ H A C*Real.exp (-H A)| /
      (∫ A in Metric.closedBall 0 r,Real.exp (-H A)) ≤
        (2*(Fintype.card δ : ℝ)*W/r)*(∑ i,‖C i‖) := by
  let K := Metric.closedBall (0 : ι → EuclideanSpace ℝ δ) r
  let Z := ∫ A in K,Real.exp (-H A)
  let B := 2*(Fintype.card δ : ℝ)*W/r
  have hunit (o : ι) (u : EuclideanSpace ℝ δ) (hu : ‖u‖ ≤ 1) :
      |∫ A in K,fderiv ℝ H A (Pi.single o u)*Real.exp (-H A)|/Z ≤ B := by
    let v : ι → EuclideanSpace ℝ δ := (r/2) • Pi.single o u
    let w (i : ι) := (s o i)^2
    have hrhalf : 0 < r/2 := div_pos hr (by norm_num)
    have hw (i : ι) : 0 ≤ w i := sq_nonneg _
    have hw1 (i : ι) : w i ≤ 1 := by dsimp only [w];nlinarith only [hs o i,hs1 o i]
    have hv : ‖v‖ ≤ r/2 := by
      dsimp only [v]
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos hrhalf,Pi.norm_single]
      nlinarith only [hu,hr]
    have hplus : ‖b+v‖ ≤ r := (norm_add_le _ _).trans (by linarith only [hb,hv])
    have hminus : ‖b-v‖ ≤ r := (norm_sub_le _ _).trans (by linarith only [hb,hv])
    have hh := block_integral_score_le hr hrR H hH b v hplus hminus w hw hw1 (hforce o)
    have he : LocalConvexity.scale w v=v := by
      funext i
      by_cases hi : i=o
      · subst i;simp [v,w,LocalConvexity.scale,hself]
      · simp [v,w,LocalConvexity.scale,hi]
    have hx (A : ι → EuclideanSpace ℝ δ) :
        fderiv ℝ H A (LocalConvexity.scale w v)*Real.exp (-H A) =
          (r/2)*(fderiv ℝ H A (Pi.single o u)*Real.exp (-H A)) := by
      rw [he]
      dsimp only [v]
      rw [map_smul,smul_eq_mul]
      ring
    simp only [hx,integral_const_mul,abs_mul,abs_of_pos hrhalf] at hh
    have ht := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (htrace o) (Nat.cast_nonneg (Fintype.card δ))) hZ.le
    have hbnd := hh.trans ht
    apply (div_le_iff₀ hZ).mpr
    change _ ≤ (2*(Fintype.card δ : ℝ)*W/r)*Z
    rw [div_mul_eq_mul_div]
    apply (le_div_iff₀ hr).mpr
    nlinarith only [hbnd]
  have hreg (A : ι → EuclideanSpace ℝ δ) (hA : A ∈ K) :
      ContDiffAt ℝ 1 H A := hH A
    ((by simpa only [K,Metric.mem_closedBall,dist_zero_right] using hA : ‖A‖ ≤ r).trans_lt hrR)
  have hd : ContinuousOn (fderiv ℝ H) K := fun A hA =>
    ((hreg A hA).continuousAt_fderiv (by norm_num)).continuousWithinAt
  have hc : ContinuousOn H K := fun A hA => (hreg A hA).continuousAt.continuousWithinAt
  have hi (v : ι → EuclideanSpace ℝ δ) :
      IntegrableOn (fun A => fderiv ℝ H A v*Real.exp (-H A)) K :=
    ((hd.clm_apply continuousOn_const).mul hc.neg.rexp).integrableOn_compact (isCompact_closedBall _ _)
  have hsingle (i : ι) : |∫ A in K,fderiv ℝ H A (Pi.single i (C i))*Real.exp (-H A)|/Z ≤ B*‖C i‖ := by
    by_cases hz : C i=0
    · simp only [hz,Pi.single_zero,map_zero,zero_mul,integral_zero,abs_zero,zero_div,norm_zero,mul_zero,le_refl]
    · let u := ‖C i‖⁻¹ • C i
      have hu : ‖u‖ ≤ 1 := (norm_smul_inv_norm (𝕜 := ℝ) hz).le
      have he : Pi.single i (C i)=‖C i‖ • (Pi.single i u : ι → EuclideanSpace ℝ δ) := by
        rw [←Pi.single_smul]
        congr 1
        dsimp only [u]
        rw [smul_smul,mul_inv_cancel₀ (norm_ne_zero_iff.mpr hz),one_smul]
      have hh := hunit i u hu
      have hx (A : ι → EuclideanSpace ℝ δ) :
          fderiv ℝ H A (Pi.single i (C i))*Real.exp (-H A) =
            ‖C i‖*(fderiv ℝ H A (Pi.single i u)*Real.exp (-H A)) := by
        rw [he,map_smul,smul_eq_mul,mul_assoc]
      simp only [hx,integral_const_mul,abs_mul,abs_norm,mul_div_assoc]
      exact (mul_le_mul_of_nonneg_left hh (norm_nonneg _)).trans_eq (mul_comm _ _)
  have he (A : ι → EuclideanSpace ℝ δ) : fderiv ℝ H A C*Real.exp (-H A) =
      ∑ i : ι,fderiv ℝ H A (Pi.single i (C i))*Real.exp (-H A) := by
    conv_lhs => rw [←Finset.univ_sum_single C]
    simp only [map_sum,Finset.sum_mul]
  rw [show (∫ A in K,fderiv ℝ H A C*Real.exp (-H A)) =
      ∑ i : ι,∫ A in K,fderiv ℝ H A (Pi.single i (C i))*Real.exp (-H A) from
    (integral_congr_ae (Filter.Eventually.of_forall he)).trans (integral_finsetSum _ (fun i _ => hi _))]
  calc
    _ ≤ (∑ i : ι,|∫ A in K,fderiv ℝ H A (Pi.single i (C i))*Real.exp (-H A)|)/Z :=
      div_le_div_of_nonneg_right (abs_sum_le_sum_abs _ _) hZ.le
    _ = ∑ i : ι,|∫ A in K,fderiv ℝ H A (Pi.single i (C i))*Real.exp (-H A)|/Z := Finset.sum_div _ _ _
    _ ≤ ∑ i : ι,B*‖C i‖ := Finset.sum_le_sum (fun i _ => hsingle i)
    _ = _ := (Finset.mul_sum _ _ _).symm


end Blocks

/-- Selected second moments and weighted support incidence control a
nonlinear local quadratic response. Supports may have unbounded size;
their exact cardinalities are charged in the incidence premise. -/
theorem integral_supported_quadratic_le {ι F E : Type*} [Fintype ι] [Fintype F] [DecidableEq ι]
    [NormedAddCommGroup E] [MeasurableSpace (ι→E)]
    (μ : Measure (ι→E)) (b C : ι→E) (S : F→Finset ι) (c : F→ℝ)
    {m K : ℝ} (hm : 0≤m) (hc : ∀ f,0≤c f)
    (hi : ∀ T : Finset ι,Integrable (fun X => ∑ i∈T,‖X i-b i‖^2) μ)
    (hM : ∀ T : Finset ι,(∫ X,∑ i∈T,‖X i-b i‖^2 ∂μ)≤m*(T.card:ℝ))
    (hrow : ∀ i,(∑ f : F,if i∈S f then c f*((S f).card:ℝ) else 0)≤K) :
    (∫ X,∑ f : F,c f*(∑ i∈S f,‖X i-b i‖^2)*(∑ i∈S f,‖C i‖) ∂μ)≤
      m*K*(∑ i,‖C i‖) := by
  have hif (f : F) : Integrable
      (fun X : ι→E => c f*(∑ i∈S f,‖X i-b i‖^2)*(∑ i∈S f,‖C i‖)) μ :=
    ((hi (S f)).const_mul (c f)).mul_const _
  rw [integral_finsetSum _ (fun f _ => hif f)]
  simp only [integral_mul_const,integral_const_mul]
  calc
    _ ≤ ∑ f : F,c f*(m*((S f).card:ℝ))*(∑ i∈S f,‖C i‖) := by
      apply Finset.sum_le_sum
      intro f _
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hM (S f)) (hc f))
        (Finset.sum_nonneg (fun _ _ => norm_nonneg _))
    _ = m*(∑ f : F,(c f*((S f).card:ℝ))*(∑ i∈S f,‖C i‖)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro f _
      ring
    _ ≤ m*(K*∑ i,‖C i‖) := mul_le_mul_of_nonneg_left
      (LocalConvexity.weighted_support_sum_le S (fun f => c f*((S f).card:ℝ))
        (fun i => ‖C i‖) (fun _ => norm_nonneg _) hrow) hm
    _ = _ := by ring


/-- An integrable local envelope pays the normalized absolute score
remainder under the same compact-chart law. Smoothness is only required
on a neighborhood of that chart. -/
theorem normalized_score_remainder_le {ι δ : Type*} [Fintype ι] [Fintype δ]
    {r R K : ℝ} (hr : 0<r) (hrR : r<R)
    (H : (ι→EuclideanSpace ℝ δ)→ℝ)
    (hH : ∀ X,‖X‖<R → ContDiffAt ℝ 3 H X)
    (b C : ι→EuclideanSpace ℝ δ) (hb : ‖b‖≤r) (hstat : fderiv ℝ H b=0)
    (L : (ι→EuclideanSpace ℝ δ)→ℝ) (hL : Continuous L)
    (hTaylor : ∀ X,‖X‖≤r →
      |fderiv ℝ H X C-fderiv ℝ (fderiv ℝ H) b (X-b) C|≤L X)
    (hmean : (∫ X,L X ∂((volume.restrict (Metric.closedBall 0 r)).tilted (fun X => -H X)))≤K) :
    (∫ X in Metric.closedBall 0 r,
      |fderiv ℝ H X C-fderiv ℝ (fderiv ℝ H) b (X-b) C| *Real.exp (-H X)) /
      (∫ X in Metric.closedBall 0 r,Real.exp (-H X))≤K := by
  let B := Metric.closedBall (0 : ι→EuclideanSpace ℝ δ) r
  let μ := (volume.restrict B).tilted (fun X => -H X)
  have hB : IsCompact B := isCompact_closedBall _ _
  have hmem : ∀ᵐ X ∂μ,X∈B :=
    (tilted_absolutelyContinuous _ _).ae_le (ae_restrict_mem measurableSet_closedBall)
  have hnorm (X : ι→EuclideanSpace ℝ δ) (hX : X∈B) : ‖X‖≤r := by
    simpa only [B,Metric.mem_closedBall,dist_zero_right] using hX
  obtain ⟨J,hJ,hJe⟩ := LogConcave.exists_contDiff_extension_ball H
    (r := (r+R)/2) (R := R) (by linarith only [hr,hrR]) (by linarith only [hrR]) hH
  have he (X : ι→EuclideanSpace ℝ δ) (hX : ‖X‖≤r) : J=ᶠ[𝓝 X] H :=
    hJe X (hX.trans_lt (by linarith only [hrR]))
  let Q (X : ι→EuclideanSpace ℝ δ) :=
    fderiv ℝ J X C-fderiv ℝ J b C-fderiv ℝ (fderiv ℝ J) b (X-b) C
  have hQ : Continuous (fun X => |Q X|) := by
    have hd := (hJ.fderiv_right (by norm_num : (2:ℕ∞ω)+1≤3)).continuous
    have hs : Continuous (fun X => fderiv ℝ J X C) := hd.clm_apply continuous_const
    unfold Q
    fun_prop
  have hQeq (X : ι→EuclideanSpace ℝ δ) (hX : X∈B) :
      Q X=fderiv ℝ H X C-fderiv ℝ (fderiv ℝ H) b (X-b) C := by
    dsimp only [Q]
    rw [(he X (hnorm X hX)).fderiv_eq,(he b hb).fderiv_eq,(he b hb).fderiv.fderiv_eq,hstat]
    simp only [_root_.zero_apply,sub_zero]
  have hiQ : Integrable (fun X => |Q X|) μ :=
    (LogConcave.memLp_tilted_compact volume (fun X => -H X) _ hQ hB 1).integrable le_rfl
  have hiL : Integrable L μ :=
    (LogConcave.memLp_tilted_compact volume (fun X => -H X) L hL hB 1).integrable le_rfl
  have hh : (∫ X,|Q X| ∂μ)≤K := by
    apply (integral_mono_ae hiQ hiL ?_).trans hmean
    filter_upwards [hmem] with X hX
    rw [hQeq X hX]
    exact hTaylor X (hnorm X hX)
  have heq : (∫ X,|Q X| ∂μ)=
      ∫ X,|fderiv ℝ H X C-fderiv ℝ (fderiv ℝ H) b (X-b) C| ∂μ := by
    apply integral_congr_ae
    filter_upwards [hmem] with X hX
    rw [hQeq X hX]
  rw [heq,LogConcave.integral_tilted_neg] at hh
  exact hh


/-- A first derivative controls the signed mean displacement, while an
integrable nonlinear Taylor envelope pays the remaining observable bias. -/
theorem abs_mean_sub_value_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [MeasurableSpace E] (μ : Measure E) [IsProbabilityMeasure μ]
    (F G : E→ℝ) (b : E) (D : E→L[ℝ] ℝ) {K : ℝ}
    (hiF : Integrable F μ) (hiδ : Integrable (fun X => X-b) μ) (hiG : Integrable G μ)
    (hTaylor : ∀ᵐ X ∂μ,|F X-F b-D (X-b)|≤G X)
    (hG : (∫ X,G X ∂μ)≤K) :
    |(∫ X,F X ∂μ)-F b|≤‖D‖*‖∫ X,X-b ∂μ‖+K := by
  let R (X : E) := F X-F b-D (X-b)
  have hiR : Integrable R μ := (hiF.sub (integrable_const (F b))).sub (D.integrable_comp hiδ)
  have hiRa : Integrable (fun X => |R X|) μ := by
    simpa only [Real.norm_eq_abs] using hiR.norm
  have hrem : (∫ X,|R X| ∂μ)≤K := (integral_mono_ae hiRa hiG hTaylor).trans hG
  have he : ((∫ X,F X ∂μ)-F b)=(∫ X,D (X-b) ∂μ)+∫ X,R X ∂μ := by
    have hh : (∫ X,R X ∂μ)=((∫ X,F X ∂μ)-F b)-(∫ X,D (X-b) ∂μ) := by
      dsimp only [R]
      rw [integral_sub (f := fun X => F X-F b) (g := fun X => D (X-b))
        (hiF.sub (integrable_const (F b))) (D.integrable_comp hiδ),
        integral_sub (f := F) (g := fun _ => F b) hiF (integrable_const (F b)),integral_const]
      simp only [probReal_univ,one_smul]
    linarith only [hh]
  have hl : |∫ X,D (X-b) ∂μ|≤‖D‖*‖∫ X,X-b ∂μ‖ := by
    rw [D.integral_comp_comm hiδ]
    exact D.le_opNorm _
  have hn : |∫ X,R X ∂μ|≤∫ X,|R X| ∂μ := by
    simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm (μ := μ) R
  rw [he]
  exact (abs_add_le _ _).trans (add_le_add hl (hn.trans hrem))


/-- Selected moment bounds integrate any nonnegative supported square
sum, charging the exact support sizes. -/
theorem integral_supported_square_le {ι F E : Type*} [Fintype F]
    [NormedAddCommGroup E] [MeasurableSpace (ι→E)]
    (μ : Measure (ι→E)) (b : ι→E) (S : F→Finset ι) (c : F→ℝ)
    {m : ℝ} (hc : ∀ f,0≤c f)
    (hi : ∀ T : Finset ι,Integrable (fun X => ∑ i∈T,‖X i-b i‖^2) μ)
    (hM : ∀ T : Finset ι,(∫ X,∑ i∈T,‖X i-b i‖^2 ∂μ)≤m*(T.card:ℝ)) :
    (∫ X,∑ f : F,c f*(∑ i∈S f,‖X i-b i‖^2) ∂μ)≤
      m*(∑ f : F,c f*((S f).card:ℝ)) := by
  rw [integral_finsetSum _ (fun f _ => (hi (S f)).const_mul (c f))]
  simp only [integral_const_mul]
  calc
    _ ≤ ∑ f : F,c f*(m*((S f).card:ℝ)) :=
      Finset.sum_le_sum (fun f _ => mul_le_mul_of_nonneg_left (hM (S f)) (hc f))
    _ = _ := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro f _
      ring


end Mettapedia.ProbabilityTheory.CompactGibbsLocalization
