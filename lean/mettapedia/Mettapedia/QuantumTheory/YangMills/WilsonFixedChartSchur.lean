/-
Copyright (c) 2026 Oruzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Oruzi
-/
import Mettapedia.QuantumTheory.YangMills.WilsonRegularCurved
import Mettapedia.ProbabilityTheory.CurvatureBrascampLieb
import Mettapedia.QuantumTheory.YangMills.WilsonBoundaryScoreForcing
import Mettapedia.ProbabilityTheory.NonlinearChartSchur

/-!
# Wilson output curvature with a fixed input chart

The retained output varies while the input chart, its exterior coordinates,
its domain and its prior remain fixed. The posterior Hamiltonian is exactly

  H_W(B) = H_base(B) + s sum_l <V0_l - W_l, M_l(B)>.

Here M is the existing ordered-path SU(2) mean and s = alpha*beta. The
normalizers in the normalized kernel remain in H_base. `posteriorLaw_eq_tilted`
and `output_curvature_identity` identify the normalized posterior and the
true negative-log second output derivative, including the direct contact
and centered score variance.

Each root coordinate enters at most two means. The local derivative bounds
therefore give the volume-independent joint error

  e = beta * (completionBudget*cutoff + 576*r + 672*delta).

For input radius at most r/2, exterior norm at most r, output chord at most
delta, r <= 1, delta <= centerGap/2304 and 2e <= beta*centerGap/2,
`output_curvature_lower` proves

  G_W'' >= schur(V0,a,c) - e*(1 + 128/centerGap^2)*sum_l c_l^2.

The full base Schur coefficient is retained. The explicit thermal tolerance
and `fixedChartThreshold p epsilon` are chosen before volume, region,
exterior, retained fields and rotation frames. If cutoff, twice the input
radius, exterior norm and output chord are at most p/sqrt(beta), the lower
bound becomes `schur - epsilon*beta*sum_l c_l^2`. All hypotheses of the
existing `WilsonRegularCovariance.Chart` remain in force. Agreement with
the primitive Wilson/Haar integral uses the existing half-cutoff bounds.

This proves curvature throughout a neighborhood for one fixed input law,
not merely separate statements at the centers of recentered laws. It is
still a regular-chart result. The error is relative to link-counting mass;
the base Schur form is not here identified with the current generated
kinetic/winding reference at W. No unconditioned Haar reserve, normalized
local-source payment, bad-region interface estimate, additive coupling
running or repeated-state closure is asserted.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000
open Finset Set MeasureTheory Filter
open scoped Classical Quaternion ContDiff Topology InnerProductSpace
namespace Mettapedia.QuantumTheory.YangMills.WilsonFixedChartSchur
open StrongCouplingCrossing WilsonDyadicGeometry WilsonBlockGauge
open SU2WilsonCoordinates SU2WilsonBlockPilot SU2WilsonAveragedBlock SU2WilsonAveragedRooted
open SU2WilsonAveragedRegional WilsonConditionalThird WilsonRegularCovariance
open WilsonRegularComparison WilsonRegularOutput WilsonRegularSchur
open WilsonKernelOutputResponse WilsonGeneratedFisher WilsonConditionalCenter
open Mettapedia.Analysis.DirectionalTaylor Mettapedia.ProbabilityTheory.LogConcave

lemma meanPair_jet_norm (n : ℕ) (V : Field n) (l : Link 4 n) (q : ℍ)
    (B : Tangent n) (hB : ∀i,‖B i‖≤1) (k : ℕ) :
    ‖iteratedFDeriv ℝ k (meanPair n V l q) B‖≤‖q‖*6^k := by
  let L := innerSL ℝ q
  have h := L.norm_iteratedFDeriv_comp_left (x:=B)
    (contDiff_mean_rootedChart n V l).contDiffAt (by simp : (k:ℕ∞ω)≤ω)
  exact h.trans (by
    rw [show ‖L‖=‖q‖ by simp [L]]
    exact mul_le_mul_of_nonneg_left (rooted_mean_jet_bound n V B hB l k) (norm_nonneg _))

lemma meanPair_first_project (n : ℕ) (V : Field n) (l : Link 4 n) (q : ℍ)
    (B A : Tangent n) :
    fderiv ℝ (meanPair n V l q) B A=
      fderiv ℝ (meanPair n V l q) B (projectSupport n (meanSupport n l) A) := by
  let P := projectSupport n (meanSupport n l)
  have he : (fun t : ℝ=>meanPair n V l q (B+t • A))=
      (fun t : ℝ=>meanPair n V l q (B+t • P A)) := by
    funext t
    apply meanPair_depends
    intro i hi
    simp only [Pi.add_apply,Pi.smul_apply,P,projectSupport_apply,hi,ite_true]
  have hd (X : Tangent n) := iteratedDeriv_line_eq (meanPair n V l q)
    (meanPair_smooth n V l q) B X 0 1
  have hA := hd A
  have hP := hd (P A)
  simp only [zero_smul,add_zero,iteratedFDeriv_one_apply] at hA hP
  rw [←hA,←hP,he]

lemma meanPair_hessian_project (n : ℕ) (V : Field n) (l : Link 4 n) (q : ℍ)
    (B A : Tangent n) :
    fderiv ℝ (fderiv ℝ (meanPair n V l q)) B A A=
      fderiv ℝ (fderiv ℝ (meanPair n V l q)) B
        (projectSupport n (meanSupport n l) A) (projectSupport n (meanSupport n l) A) := by
  let P := projectSupport n (meanSupport n l)
  have he : (fun t : ℝ=>meanPair n V l q (B+t • A))=
      (fun t : ℝ=>meanPair n V l q (B+t • P A)) := by
    funext t
    apply meanPair_depends
    intro i hi
    simp only [Pi.add_apply,Pi.smul_apply,P,projectSupport_apply,hi,ite_true]
  have hd (X : Tangent n) := iteratedDeriv_line_eq (meanPair n V l q)
    (meanPair_smooth n V l q) B X 0 2
  have hA := hd A
  have hP := hd (P A)
  have hh (X : Tangent n) : (fun _ : Fin 2=>X)=![X,X] := by ext i;fin_cases i <;> rfl
  simp only [zero_smul,add_zero,hh,iteratedFDeriv_two_apply,Matrix.cons_val_zero,Matrix.cons_val_one] at hA hP
  rw [←hA,←hP,he]

lemma meanPair_hessian_norm (n : ℕ) (V : Field n) (l : Link 4 n) (q : ℍ)
    (B A C : Tangent n) (hB : ∀i,‖B i‖≤1) :
    |fderiv ℝ (fderiv ℝ (meanPair n V l q)) B A C|≤36*‖q‖*‖A‖*‖C‖ := by
  have h := @ContinuousMultilinearMap.le_opNorm ℝ (Fin 2) (fun _=>Tangent n) ℝ
    inferInstance (fun _=>inferInstance) (fun _=>inferInstance) inferInstance inferInstance inferInstance
    (iteratedFDeriv ℝ 2 (meanPair n V l q) B) ![A,C]
  have hj := meanPair_jet_norm n V l q B hB 2
  simp only [iteratedFDeriv_two_apply,Matrix.cons_val_zero,Matrix.cons_val_one,
    Fin.prod_univ_two] at h
  apply h.trans
  calc
    _≤(‖q‖*6^2)*(‖A‖*‖C‖) := mul_le_mul_of_nonneg_right hj (by positivity)
    _=_ := by ring

lemma meanPair_second_local (n : ℕ) (V : Field n) (l : Link 4 n) (q : ℍ)
    (B A : Tangent n) (hB : ∀i,‖B i‖≤1) :
    |fderiv ℝ (fderiv ℝ (meanPair n V l q)) B A A|≤
      36*‖q‖*(∑i∈meanSupport n l,‖A i‖^2) := by
  rw [meanPair_hessian_project]
  exact (meanPair_hessian_norm n V l q B _ _ hB).trans (by
    rw [mul_assoc,←pow_two]
    exact mul_le_mul_of_nonneg_left (projectSupport_square n (meanSupport n l) A) (by positivity))

lemma meanPair_first_change (n : ℕ) (V : Field n) (l : Link 4 n) (q : ℍ)
    (B A : Tangent n) (hB : ‖B‖≤1) :
    |fderiv ℝ (meanPair n V l q) B A-fderiv ℝ (meanPair n V l q) 0 A|≤
      36*‖q‖*‖A‖*‖B‖ := by
  let F := meanPair n V l q
  have hc := (meanPair_smooth n V l q).fderiv_right (m:=ω) (by simp)
  have hg : ContDiff ℝ ω (fun X : Tangent n=>fderiv ℝ F X A) := hc.clm_apply contDiff_const
  have hd (X : Tangent n) : fderiv ℝ (fun Y : Tangent n=>fderiv ℝ F Y A) X=
      (fderiv ℝ (fderiv ℝ F) X).flip A := by
    ext C
    rw [fderiv_clm_apply (hc.differentiable (by simp) X) (differentiableAt_const _)]
    simp [F]
  have hn (X : Tangent n) (hX : X∈Metric.closedBall (0:Tangent n) 1) :
      ‖fderiv ℝ (fun Y : Tangent n=>fderiv ℝ F Y A) X‖≤36*‖q‖*‖A‖ := by
    rw [hd]
    apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    intro C
    exact (meanPair_hessian_norm n V l q X C A (fun i=>
      (norm_le_pi_norm X i).trans (by simpa using hX))).trans_eq (by ring)
  have h := (convex_closedBall (0:Tangent n) 1).norm_image_sub_le_of_norm_fderiv_le
    (fun X _=>hg.differentiable (by simp) X) hn
    (by simp : (0:Tangent n)∈Metric.closedBall 0 1) (by simpa using hB : B∈Metric.closedBall 0 1)
  simpa only [sub_zero,Real.norm_eq_abs,F] using h

lemma meanPair_first_norm_bound (n : ℕ) (V : Field n) (l : Link 4 n) (q : ℍ)
    (B A : Tangent n) (hB : ∀i,‖B i‖≤1) :
    |fderiv ℝ (meanPair n V l q) B A|≤6*‖q‖*‖A‖ := by
  have hj := meanPair_jet_norm n V l q B hB 1
  rw [norm_iteratedFDeriv_one,pow_one] at hj
  exact ((fderiv ℝ (meanPair n V l q) B).le_opNorm A).trans
    ((mul_le_mul_of_nonneg_right hj (norm_nonneg _)).trans_eq (by ring))

/-- Exact output displacement in the fixed fine coordinates. -/
def outputShift (n : ℕ) (s : ℝ) (V W : Field n) (B : Tangent n) : ℝ :=
  s*∑l,meanPair n V l (quaternion (V l)-quaternion (W l)) B

lemma outputShift_smooth (n : ℕ) (s : ℝ) (V W : Field n) :
    ContDiff ℝ ω (outputShift n s V W) :=
  contDiff_const.mul (ContDiff.sum (fun l _=>meanPair_smooth n V l _))

lemma outputShift_second (n : ℕ) (s : ℝ) (V W : Field n) (B A : Tangent n) :
    fderiv ℝ (fderiv ℝ (outputShift n s V W)) B A A=
      s*∑l,fderiv ℝ (fderiv ℝ (meanPair n V l
        (quaternion (V l)-quaternion (W l)))) B A A := by
  unfold outputShift
  rw [hessian_const_mul _ _ ((ContDiff.sum (fun l _=>meanPair_smooth n V l _)).of_le (by simp)),
    Mettapedia.Analysis.QuadraticCompletion.hessian_sum _
      (fun l=>(meanPair_smooth n V l _).of_le (by simp))]

lemma outputShift_second_bound (n : ℕ) {s δ : ℝ} (hs : 0≤s) (hδ : 0≤δ)
    (V W : Field n) (hW : ∀l,‖quaternion (V l)-quaternion (W l)‖≤δ)
    (B A : Tangent n) (hB : ∀i,‖B i‖≤1) :
    |fderiv ℝ (fderiv ℝ (outputShift n s V W)) B A A|≤
      72*s*δ*(∑i,‖A i‖^2) := by
  rw [outputShift_second,abs_mul,abs_of_nonneg hs]
  have hh : (∑l,|fderiv ℝ (fderiv ℝ (meanPair n V l
      (quaternion (V l)-quaternion (W l)))) B A A|)≤
      72*δ*(∑i,‖A i‖^2) := by
    calc
      _≤∑l,36*δ*(∑i∈meanSupport n l,‖A i‖^2) := by
        apply sum_le_sum
        intro l _
        exact (meanPair_second_local n V l _ B A hB).trans
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hW l) (by norm_num)) (by positivity))
      _≤(36*δ)*(2*∑i,‖A i‖^2) := by
        rw [←mul_sum]
        exact mul_le_mul_of_nonneg_left
          (WilsonBoundaryScoreForcing.meanSupport_sum_le n _ (fun _=>sq_nonneg _)) (by positivity)
      _=_ := by ring
  exact (mul_le_mul_of_nonneg_left ((abs_sum_le_sum_abs _ _).trans hh) hs).trans_eq (by ring)

/-- The conditional Hamiltonian after moving only the retained output. -/
def posteriorHamiltonian (R : Chart) (W : Field R.n) (B : Noise R) : ℝ :=
  (oneProfile R).hamiltonian B+outputShift R.n (R.α*R.β) R.retained W
    (freezeCoordinates R.region R.exterior B)

lemma posteriorHamiltonian_smooth (R : Chart) (W : Field R.n) :
    ContDiff ℝ 4 (posteriorHamiltonian R W) :=
  (oneProfile R).smooth.add (((outputShift_smooth R.n (R.α*R.β) R.retained W).of_le (by simp)).comp
    (contDiff_freezeCoordinates R.region R.exterior))

lemma posteriorHamiltonian_hessian (R : Chart) (W : Field R.n) (B A : Noise R) :
    fderiv ℝ (fderiv ℝ (posteriorHamiltonian R W)) B A A=
      fderiv ℝ (fderiv ℝ (oneProfile R).hamiltonian) B A A+
        fderiv ℝ (fderiv ℝ (outputShift R.n (R.α*R.β) R.retained W))
          (freezeCoordinates R.region R.exterior B) (insertCoordinates R.region A) (insertCoordinates R.region A) := by
  have hc := (outputShift_smooth R.n (R.α*R.β) R.retained W).of_le (by simp : (2:ℕ∞ω)≤ω)
  have he := hessian_add (oneProfile R).hamiltonian
    (outputShift R.n (R.α*R.β) R.retained W ∘ freezeCoordinates R.region R.exterior)
    ((oneProfile R).smooth.of_le (by norm_num))
    (hc.comp (contDiff_freezeCoordinates R.region R.exterior)) B A A
  simp only [Function.comp_def] at he
  unfold posteriorHamiltonian
  rw [he]
  congr 1
  simpa only [Function.comp_def,freezeCoordinates] using
    hessian_comp_affine_apply_on_open (outputShift R.n (R.α*R.β) R.retained W) (insertCoordinates R.region)
      (fun i=>if i∈R.region then 0 else R.exterior i) isOpen_univ hc.contDiffOn B A A (mem_univ _)

lemma posteriorHamiltonian_lower (R : Chart) {δ : ℝ} (hδ : 0≤δ)
    (W : Field R.n) (hW : ∀l,‖quaternion (R.retained l)-quaternion (W l)‖≤δ)
    (B A : Noise R) (hB : ‖B‖≤1) (hb : ∀i∉R.region,‖R.exterior i‖≤1) :
    R.β*(centerGap/2-576*δ)*(∑i,‖A i‖^2)≤
      fderiv ℝ (fderiv ℝ (posteriorHamiltonian R W)) B A A := by
  have hβ : 0≤R.β := by linarith [R.coupling]
  have hs : 0≤R.α*R.β := mul_nonneg (by linarith [R.width_lower]) hβ
  have hnorm := norm_freezeCoordinates_le R.region R.exterior B zero_le_one hB hb
  have he := (abs_le.mp (outputShift_second_bound R.n hs hδ R.retained W hW
    (freezeCoordinates R.region R.exterior B) (insertCoordinates R.region A)
    (fun i=>(norm_le_pi_norm _ i).trans hnorm))).1
  rw [sum_norm_sq_insertCoordinates] at he
  have hl := (oneProfile R).lower B A
  have hw := mul_le_mul_of_nonneg_right R.width_upper
    (show 0≤72*R.β*δ*(∑i,‖A i‖^2) by positivity)
  rw [posteriorHamiltonian_hessian]
  nlinarith only [he,hl,hw]

lemma posteriorHamiltonian_gap (R : Chart) {δ : ℝ} (hδ : 0≤δ)
    (hsmall : δ≤centerGap/2304) (W : Field R.n)
    (hW : ∀l,‖quaternion (R.retained l)-quaternion (W l)‖≤δ)
    (B A : Noise R) (hB : ‖B‖≤1) (hb : ∀i∉R.region,‖R.exterior i‖≤1) :
    (R.β*centerGap/4)*(∑i,‖A i‖^2)≤
      fderiv ℝ (fderiv ℝ (posteriorHamiltonian R W)) B A A := by
  have h := posteriorHamiltonian_lower R hδ W hW B A hB hb
  have he := mul_le_mul_of_nonneg_right hsmall
    (show 0≤576*R.β*(∑i,‖A i‖^2) by positivity [R.coupling])
  nlinarith only [h,he]

lemma meanPair_sub_first (n : ℕ) (V : Field n) (l : Link 4 n) (q z : ℍ)
    (B A : Tangent n) :
    fderiv ℝ (meanPair n V l (q-z)) B A=
      fderiv ℝ (meanPair n V l q) B A-fderiv ℝ (meanPair n V l z) B A := by
  have he : meanPair n V l (q-z)=meanPair n V l q-meanPair n V l z := by
    funext X
    exact inner_sub_left _ _ _
  rw [he,fderiv_sub ((meanPair_smooth n V l q).differentiable (by simp) B)
    ((meanPair_smooth n V l z).differentiable (by simp) B)]
  rfl

lemma meanPair_first_displaced (n : ℕ) (V : Field n) (l : Link 4 n) (q z : ℍ)
    {r δ : ℝ} (_hr : 0≤r) (hr1 : r≤1) (_hδ : 0≤δ) (hq : ‖q‖≤1) (hqz : ‖q-z‖≤δ)
    (B A : Tangent n) (hB : ‖B‖≤r) :
    |fderiv ℝ (meanPair n V l q) B A-fderiv ℝ (meanPair n V l z) 0 A|≤
      (36*r+6*δ)*‖projectSupport n (meanSupport n l) A‖ := by
  rw [meanPair_first_project n V l q B A,meanPair_first_project n V l z 0 A]
  let X := projectSupport n (meanSupport n l) A
  have h1 := meanPair_first_change n V l q B X (hB.trans hr1)
  have h2 := meanPair_first_norm_bound n V l (q-z) 0 X (by simp)
  rw [meanPair_sub_first] at h2
  have h1' : |fderiv ℝ (meanPair n V l q) B X-fderiv ℝ (meanPair n V l q) 0 X|≤36*r*‖X‖ := by
    have hh := mul_le_mul hq hB (norm_nonneg _) zero_le_one
    have hc := mul_le_mul_of_nonneg_left hh (show 0≤36*‖X‖ by positivity)
    exact h1.trans (by nlinarith only [hc])
  have h2' : |fderiv ℝ (meanPair n V l q) 0 X-fderiv ℝ (meanPair n V l z) 0 X|≤6*δ*‖X‖ :=
    h2.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hqz (by norm_num)) (norm_nonneg _))
  exact (abs_sub_le _ (fderiv ℝ (meanPair n V l q) 0 X) _).trans
    ((add_le_add h1' h2').trans_eq (by ring))

lemma meanPair_displaced_contact (n : ℕ) (V W : Field n) (l : Link 4 n)
    {r δ : ℝ} (_hr : 0≤r) (hr1 : r≤1)
    (hW : ‖quaternion (V l)-quaternion (W l)‖≤δ)
    (B : Tangent n) (hB : ‖B‖≤r) :
    |meanPair n V l (quaternion (W l)) B-1|≤6*r+δ := by
  have h1 := meanPair_difference_bound n V l (quaternion (W l))
    (by simp only [norm_quaternion];norm_num) B (hB.trans hr1)
  have hi : ⟪quaternion (V l),quaternion (V l)⟫_ℝ=1 := by
    rw [real_inner_self_eq_norm_sq,norm_quaternion]
    norm_num
  have h2 : |meanPair n V l (quaternion (W l)) 0-1|≤δ := by
    rw [meanPair_zero,←hi,←inner_sub_left]
    have h := abs_real_inner_le_norm (quaternion (W l)-quaternion (V l)) (quaternion (V l))
    rw [norm_quaternion,mul_one,norm_sub_rev] at h
    exact h.trans hW
  exact (abs_sub_le _ (meanPair n V l (quaternion (W l)) 0) _).trans
    (add_le_add (h1.trans (mul_le_mul_of_nonneg_left hB (by norm_num))) h2)

lemma mixed_sum_error (n : ℕ) (V : Field n) (q z : Link 4 n→ℍ)
    {r δ : ℝ} (hr : 0≤r) (hr1 : r≤1) (hδ : 0≤δ)
    (hq : ∀l,‖q l‖≤1) (hqz : ∀l,‖q l-z l‖≤δ)
    (B A : Tangent n) (hB : ‖B‖≤r) (c : Link 4 n→ℝ) :
    2*|∑l,c l*(fderiv ℝ (meanPair n V l (q l)) B A-
      fderiv ℝ (meanPair n V l (z l)) 0 A)|≤
        (36*r+6*δ)*((∑l,c l^2)+2*∑i,‖A i‖^2) := by
  let K : ℝ := 36*r+6*δ
  have hK : 0≤K := by dsimp [K];positivity
  have hl (l : Link 4 n) :
      2*|c l*(fderiv ℝ (meanPair n V l (q l)) B A-
        fderiv ℝ (meanPair n V l (z l)) 0 A)|≤
          K*(c l^2+‖projectSupport n (meanSupport n l) A‖^2) := by
    have hb := mul_le_mul_of_nonneg_left
      (meanPair_first_displaced n V l (q l) (z l) hr hr1 hδ (hq l) (hqz l) B A hB)
      (abs_nonneg (c l))
    have hs := mul_nonneg hK (sq_nonneg (|c l|-‖projectSupport n (meanSupport n l) A‖))
    change |c l| * |_ - _| ≤ |c l| * (K * _) at hb
    rw [abs_mul]
    change _≤K*(_+_)
    simp only [sub_sq,sq_abs] at hs
    nlinarith only [hb,hs]
  have hsum := sum_le_sum (fun l (_ : l∈(univ : Finset (Link 4 n)))=>hl l)
  have hsupport := WilsonBoundaryScoreForcing.sum_projectSupport_square n A
  have hc := mul_le_mul_of_nonneg_left hsupport hK
  have habs := mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs
    (fun l=>c l*(fderiv ℝ (meanPair n V l (q l)) B A-
      fderiv ℝ (meanPair n V l (z l)) 0 A)) univ) (by norm_num : (0:ℝ)≤2)
  simp only [←mul_sum,mul_add,sum_add_distrib] at hsum
  dsimp only [K,Mettapedia.ProbabilityTheory.LocalConvexity.mass] at hc
  dsimp only [K] at hsum
  nlinarith only [hsum,hc,habs]


open WilsonConvexCompletion Mettapedia.ProbabilityTheory.LocalConvexity

/-- Output score, with the input coordinates and integration region unchanged. -/
def posteriorScore (R : Chart) (W : Field R.n) (a : Link 4 R.n→Frame)
    (c : Link 4 R.n→ℝ) (B : Noise R) : ℝ :=
  (R.α*R.β)*∑l,c l*meanPair R.n R.retained l (generator (a l)*quaternion (W l))
    (freezeCoordinates R.region R.exterior B)

/-- The direct second rotation contact for the same output and input chart. -/
def posteriorContact (R : Chart) (W : Field R.n)
    (c : Link 4 R.n→ℝ) (B : Noise R) : ℝ :=
  (R.α*R.β)*∑l,c l^2*meanPair R.n R.retained l (quaternion (W l))
    (freezeCoordinates R.region R.exterior B)

lemma posteriorScore_smooth (R : Chart) (W : Field R.n) (a : Link 4 R.n→Frame)
    (c : Link 4 R.n→ℝ) : ContDiff ℝ ω (posteriorScore R W a c) :=
  contDiff_const.mul (ContDiff.sum (fun l _=>contDiff_const.mul
    ((meanPair_smooth R.n R.retained l _).comp (contDiff_freezeCoordinates R.region R.exterior))))

lemma posteriorContact_smooth (R : Chart) (W : Field R.n)
    (c : Link 4 R.n→ℝ) : ContDiff ℝ ω (posteriorContact R W c) :=
  contDiff_const.mul (ContDiff.sum (fun l _=>contDiff_const.mul
    ((meanPair_smooth R.n R.retained l _).comp (contDiff_freezeCoordinates R.region R.exterior))))

lemma posteriorScore_first (R : Chart) (W : Field R.n) (a : Link 4 R.n→Frame)
    (c : Link 4 R.n→ℝ) (B A : Noise R) :
    fderiv ℝ (posteriorScore R W a c) B A=(R.α*R.β)*∑l,c l*
      fderiv ℝ (meanPair R.n R.retained l (generator (a l)*quaternion (W l)))
        (freezeCoordinates R.region R.exterior B) (insertCoordinates R.region A) := by
  have hfreeze : HasFDerivAt (freezeCoordinates R.region R.exterior) (insertCoordinates R.region) B :=
    (insertCoordinates R.region).hasFDerivAt.add_const (fun i=>if i∈R.region then 0 else R.exterior i)
  have hd (l : Link 4 R.n) := ((meanPair_smooth R.n R.retained l
    (generator (a l)*quaternion (W l))).differentiable (by simp) _).hasFDerivAt.comp B hfreeze
  have hs := ((HasFDerivAt.fun_sum (fun l (_ : l∈(univ : Finset (Link 4 R.n)))=>
    (hd l).const_mul (c l))).const_mul (R.α*R.β)).fderiv
  unfold posteriorScore
  simpa only [Function.comp_def,_root_.sum_apply,_root_.smul_apply,
    ContinuousLinearMap.comp_apply,smul_eq_mul] using
      congrArg (fun L : Noise R→L[ℝ] ℝ=>L A) hs

lemma posteriorScore_error (R : Chart) {r δ : ℝ} (hr : 0≤r) (hr1 : r≤1) (hδ : 0≤δ)
    (W : Field R.n) (hW : ∀l,‖quaternion (R.retained l)-quaternion (W l)‖≤δ)
    (a : Link 4 R.n→Frame) (c : Link 4 R.n→ℝ)
    (B A : Noise R) (hB : ‖B‖≤r) (hb : ∀i∉R.region,‖R.exterior i‖≤r) :
    2*|fderiv ℝ (posteriorScore R W a c) B A-source R a c A|≤
      (R.α*R.β)*(36*r+6*δ)*((∑l,c l^2)+2*∑i,‖A i‖^2) := by
  have hnorm := norm_freezeCoordinates_le R.region R.exterior B hr hB hb
  have hs : 0≤R.α*R.β := mul_nonneg (by linarith [R.width_lower]) (by linarith [R.coupling])
  have hqz (l : Link 4 R.n) :
      ‖generator (a l)*quaternion (W l)-generator (a l)*quaternion (R.retained l)‖≤δ := by
    rw [←mul_sub,norm_mul,show ‖generator (a l)‖=1 from norm_quaternion (a l).val,one_mul,norm_sub_rev]
    exact hW l
  have hh := mixed_sum_error R.n R.retained
    (fun l=>generator (a l)*quaternion (W l))
    (fun l=>generator (a l)*quaternion (R.retained l)) hr hr1 hδ
    (fun l=>generator_norm (a l) (W l)) hqz
    (freezeCoordinates R.region R.exterior B) (insertCoordinates R.region A) hnorm c
  rw [sum_norm_sq_insertCoordinates] at hh
  have he : source R a c A=(R.α*R.β)*∑l,c l*fderiv ℝ
      (meanPair R.n R.retained l (generator (a l)*quaternion (R.retained l))) 0
        (insertCoordinates R.region A) := by
    simp only [source,_root_.sum_apply,_root_.smul_apply,ContinuousLinearMap.comp_apply,
      smul_eq_mul,mul_sum]
    apply sum_congr rfl
    intro l _
    ring
  rw [posteriorScore_first,he,←mul_sub,←sum_sub_distrib]
  simp only [←mul_sub,abs_mul,abs_of_nonneg hs]
  nlinarith only [mul_le_mul_of_nonneg_left hh hs]

lemma posteriorContact_error (R : Chart) {r δ : ℝ} (hr : 0≤r) (hr1 : r≤1)
    (W : Field R.n) (hW : ∀l,‖quaternion (R.retained l)-quaternion (W l)‖≤δ)
    (c : Link 4 R.n→ℝ) (B : Noise R) (hB : ‖B‖≤r)
    (hb : ∀i∉R.region,‖R.exterior i‖≤r) :
    |posteriorContact R W c B-(R.α*R.β)*(∑l,c l^2)|≤
      (R.α*R.β)*(6*r+δ)*(∑l,c l^2) := by
  have hnorm := norm_freezeCoordinates_le R.region R.exterior B hr hB hb
  have hs : 0≤R.α*R.β := mul_nonneg (by linarith [R.width_lower]) (by linarith [R.coupling])
  have he : posteriorContact R W c B-(R.α*R.β)*(∑l,c l^2)=
      (R.α*R.β)*∑l,c l^2*(meanPair R.n R.retained l (quaternion (W l))
        (freezeCoordinates R.region R.exterior B)-1) := by
    simp only [posteriorContact,mul_sub,mul_one,sum_sub_distrib]
  rw [he,abs_mul,abs_of_nonneg hs]
  apply (mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) hs).trans
  have hh := sum_le_sum (fun l (_ : l∈(univ : Finset (Link 4 R.n)))=>
    mul_le_mul_of_nonneg_left
      (meanPair_displaced_contact R.n R.retained W l hr hr1 (hW l)
        (freezeCoordinates R.region R.exterior B) hnorm) (sq_nonneg (c l)))
  simpa only [abs_mul,abs_pow,sq_abs,←sum_mul,mul_assoc,mul_comm,mul_left_comm] using
    mul_le_mul_of_nonneg_left hh hs

lemma baseHessian_error (R : Chart) (B A : Noise R) :
    |fderiv ℝ (fderiv ℝ (oneProfile R).hamiltonian) B A A-hessian R A A|≤
      R.β*completionBudget*R.cutoff*(∑i,‖A i‖^2) := by
  rw [(oneProfile R).hessian,hessian_primitive]
  simpa only [mass,sum_norm_sq_insertCoordinates] using fullHamiltonian_error R
    (oneProfile R).weights (oneProfile R).bounded (freezeCoordinates R.region R.exterior B)
      (insertCoordinates R.region A)

/-- A local joint-Hessian error; it does not multiply a previous-level estimate. -/
def jointError (R : Chart) (r δ : ℝ) : ℝ :=
  R.β*(completionBudget*R.cutoff+576*r+672*δ)

lemma jointError_nonneg (R : Chart) {r δ : ℝ} (hr : 0≤r) (hδ : 0≤δ) :
    0≤jointError R r δ := by
  unfold jointError
  positivity [R.coupling,R.cutoff_pos,completionBudget_pos]

lemma joint_cost_error (R : Chart) {r δ : ℝ} (hr : 0≤r) (hr1 : r≤1) (hδ : 0≤δ)
    (W : Field R.n) (hW : ∀l,‖quaternion (R.retained l)-quaternion (W l)‖≤δ)
    (a : Link 4 R.n→Frame) (c : Link 4 R.n→ℝ)
    (B A : Noise R) (hB : ‖B‖≤r) (hb : ∀i∉R.region,‖R.exterior i‖≤r) :
    (R.α*R.β)*(∑l,c l^2)-2*source R a c A+hessian R A A-
      jointError R r δ*((∑l,c l^2)+(∑i,‖A i‖^2))≤
        posteriorContact R W c B-2*fderiv ℝ (posteriorScore R W a c) B A+
          fderiv ℝ (fderiv ℝ (posteriorHamiltonian R W)) B A A := by
  have hc := (abs_le.mp (posteriorContact_error R hr hr1 W hW c B hB hb)).1
  have hs := posteriorScore_error R hr hr1 hδ W hW a c B A hB hb
  have hs' := le_abs_self (fderiv ℝ (posteriorScore R W a c) B A-source R a c A)
  have hh := (abs_le.mp (baseHessian_error R B A)).1
  have hβ : 0≤R.β := by linarith [R.coupling]
  have hαβ : 0≤R.α*R.β := mul_nonneg (by linarith [R.width_lower]) hβ
  have hnorm := norm_freezeCoordinates_le R.region R.exterior B hr hB hb
  have ht := (abs_le.mp (outputShift_second_bound R.n hαβ hδ R.retained W hW
    (freezeCoordinates R.region R.exterior B) (insertCoordinates R.region A)
    (fun i=>(norm_le_pi_norm _ i).trans (hnorm.trans hr1)))).1
  rw [sum_norm_sq_insertCoordinates] at ht
  have hM : 0≤∑l,c l^2 := sum_nonneg (fun _ _=>sq_nonneg _)
  have hA : 0≤∑i,‖A i‖^2 := sum_nonneg (fun _ _=>sq_nonneg _)
  have hw := mul_le_mul_of_nonneg_right R.width_upper
    (show 0≤R.β*((42*r+7*δ)*(∑l,c l^2)+(72*r+84*δ)*(∑i,‖A i‖^2)) by positivity)
  have hrc : 0≤R.β*(240*r+616*δ+completionBudget*R.cutoff)*(∑l,c l^2) := by
    positivity [completionBudget_pos,R.cutoff_pos]
  rw [posteriorHamiltonian_hessian]
  unfold jointError
  nlinarith only [hc,hs,hs',hh,ht,hw,hrc]


/-- The exact normalized conditional law with only the output changed. -/
def posteriorLaw (R : Chart) (W : Field R.n) : Measure (Noise R) :=
  (volume.restrict (Metric.ball 0 R.r)).tilted (fun B=>-posteriorHamiltonian R W B)

lemma posteriorLaw_probability (R : Chart) (W : Field R.n) :
    IsProbabilityMeasure (posteriorLaw R W) :=
  ball_tilted_probability (posteriorHamiltonian R W) R.radius_pos
    (posteriorHamiltonian_smooth R W).continuous.continuousOn

/-- The signed nonlinear reserve under one unchanged input chart and prior. -/
theorem signed_lower (R : Chart) {r δ : ℝ} (hr : 0≤r) (hr1 : r≤1) (hδ : 0≤δ)
    (hδsmall : δ≤centerGap/2304) (hradius : 2*R.r≤r)
    (herror : 2*jointError R r δ≤R.β*centerGap/2)
    (W : Field R.n) (hW : ∀l,‖quaternion (R.retained l)-quaternion (W l)‖≤δ)
    (hb : ∀i∉R.region,‖R.exterior i‖≤r)
    (a : Link 4 R.n→Frame) (c : Link 4 R.n→ℝ) :
    schur R a c-jointError R r δ*((∑l,c l^2)+2*(∑i,‖lift R a c i‖^2))≤
      (∫B,posteriorContact R W c B ∂posteriorLaw R W)-
        _root_.ProbabilityTheory.variance (posteriorScore R W a c) (posteriorLaw R W) := by
  apply Mettapedia.ProbabilityTheory.NonlinearChartSchur.signed_lower_of_reference R.radius_pos
    (posteriorHamiltonian R W) (posteriorScore R W a c) (posteriorContact R W c)
    ((posteriorHamiltonian_smooth R W).of_le (by norm_num))
    ((posteriorScore_smooth R W a c).of_le (by simp))
    ((posteriorContact_smooth R W c).of_le (by simp))
    (hessian R) (hessian_symm R) (source R a c) (lift R a c) (lift_stationary R a c)
    ((R.α*R.β)*(∑l,c l^2)) (∑l,c l^2) (jointError R r δ) (R.β*centerGap/2)
    (jointError_nonneg R hr hδ) herror (fun A=>(zeroProfile R).lower 0 A)
  · intro B hB A hA
    have hp : 0<(R.β*centerGap/4)*mass A :=
      mul_pos (by positivity [centerGap_pos,R.coupling]) ((mass_pos_iff A).mpr hA)
    exact hp.trans_le (posteriorHamiltonian_gap R hδ hδsmall W hW B A
      ((hB.trans hradius).trans hr1) (fun i hi=>(hb i hi).trans hr1))
  · intro B hB A
    exact joint_cost_error R hr hr1 hδ W hW a c B A (hB.trans hradius) hb

/-- The error is volume-independent and keeps the full quadratic Schur coefficient. -/
theorem signed_lower_counting (R : Chart) {r δ : ℝ} (hr : 0≤r) (hr1 : r≤1) (hδ : 0≤δ)
    (hδsmall : δ≤centerGap/2304) (hradius : 2*R.r≤r)
    (herror : 2*jointError R r δ≤R.β*centerGap/2)
    (W : Field R.n) (hW : ∀l,‖quaternion (R.retained l)-quaternion (W l)‖≤δ)
    (hb : ∀i∉R.region,‖R.exterior i‖≤r)
    (a : Link 4 R.n→Frame) (c : Link 4 R.n→ℝ) :
    schur R a c-jointError R r δ*(1+128/centerGap^2)*(∑l,c l^2)≤
      (∫B,posteriorContact R W c B ∂posteriorLaw R W)-
        _root_.ProbabilityTheory.variance (posteriorScore R W a c) (posteriorLaw R W) := by
  apply le_trans ?_ (signed_lower R hr hr1 hδ hδsmall hradius herror W hW hb a c)
  have hm := WilsonRegularCurved.lift_mass_bound R a c
  have hsmall : (∑i,‖lift R a c i‖^2)≤(64/centerGap^2)*(∑l,c l^2) := by
    rw [div_mul_eq_mul_div]
    apply (le_div_iff₀ (sq_pos_of_pos centerGap_pos)).mpr
    nlinarith only [hm]
  have he := mul_le_mul_of_nonneg_left hsmall (jointError_nonneg R hr hδ)
  have hid : (128:ℝ)/centerGap^2=2*(64/centerGap^2) := by ring
  rw [hid]
  nlinarith only [he]


open SU2WilsonAveragedKernel WilsonBlockElimination WilsonGeneratedCurvature
open SU2WilsonAveragedPaths WilsonConditionalFisher

lemma productDensity_ratio (n : ℕ) (s : ℝ) (V W : Field n) (B : Tangent n) :
    productDensity s (mean (rootedChart n V B)) W/
      productDensity s (mean (rootedChart n V B)) V=Real.exp (-outputShift n s V W B) := by
  unfold productDensity
  rw [←prod_div_distrib]
  have h (l : Link 4 n) : rho s (mean (rootedChart n V B) l) (W l)/
      rho s (mean (rootedChart n V B) l) (V l)=
        Real.exp (-(s*meanPair n V l (quaternion (V l)-quaternion (W l)) B)) := by
    unfold rho SU2WilsonAveragedKernel.weight
    simp only [ContinuousMap.coe_mk]
    rw [div_div_div_cancel_right₀ (Z_pos s (mean (rootedChart n V B) l)).ne' _ _,←Real.exp_sub]
    congr 1
    simp only [pairing,meanPair,inner_sub_left]
    ring
  simp_rw [h]
  rw [←Real.exp_sum]
  congr 1
  simp only [outputShift,mul_sum,sum_neg_distrib]

lemma posteriorLaw_eq_tilted (R : Chart) (W : Field R.n) :
    posteriorLaw R W=(oneProfile R).law.tilted (fun B=>
      -outputShift R.n (R.α*R.β) R.retained W (freezeCoordinates R.region R.exterior B)) := by
  have hi : Integrable (fun B : Noise R=>Real.exp (-(oneProfile R).hamiltonian B))
      (volume.restrict (Metric.ball 0 R.r)) :=
    (((oneProfile R).smooth.continuous.neg.rexp).continuousOn.integrableOn_compact
      (isCompact_closedBall (0:Noise R) R.r)).mono_set Metric.ball_subset_closedBall
  unfold posteriorLaw Profile.law
  rw [tilted_tilted hi]
  apply congrArg (fun f : Noise R→ℝ=>(volume.restrict (Metric.ball 0 R.r)).tilted f)
  funext B
  simp only [posteriorHamiltonian,Pi.add_apply,neg_add]

lemma posterior_integral (R : Chart) (W : Field R.n) (F : Noise R→ℝ) :
    (∫B,F B ∂posteriorLaw R W)=
      (∫B : WilsonRegularOutput.Space R,F (closedBallPiInclusion R.r B)*
        Real.exp (-outputShift R.n (R.α*R.β) R.retained W (coordinates R B))
          ∂(oneProfile R).system.law)/
      (∫B : WilsonRegularOutput.Space R,Real.exp (-outputShift R.n (R.α*R.β)
        R.retained W (coordinates R B)) ∂(oneProfile R).system.law) := by
  rw [posteriorLaw_eq_tilted,integral_tilted_neg]
  congr 1
  · exact ((oneProfile R).measurePreserving.integral_comp
      (measurableEmbedding_closedBallPiInclusion R.r) _).symm
  · exact ((oneProfile R).measurePreserving.integral_comp
      (measurableEmbedding_closedBallPiInclusion R.r) _).symm

local instance fixed_space_nonempty (R : Chart) : Nonempty (WilsonRegularOutput.Space R) :=
  ⟨fun _=>⟨0,by simpa only [Metric.mem_closedBall,dist_self] using R.radius_pos.le⟩⟩
local instance fixed_base_probability (R : Chart) : IsProbabilityMeasure (oneProfile R).system.law :=
  (oneProfile R).system.probability

lemma joint_displaced (R : Chart) (W : Field R.n) (B : WilsonRegularOutput.Space R) :
    jointDensity (R.α*R.β) (centers R) (counterweight R) (W,B)=
      Real.exp (-outputShift R.n (R.α*R.β) R.retained W (coordinates R B)) := by
  change (productDensity (R.α*R.β) (centers R B) R.retained)⁻¹*
    productDensity (R.α*R.β) (centers R B) W=_
  rw [mul_comm,←div_eq_mul_inv]
  exact productDensity_ratio R.n (R.α*R.β) R.retained W (coordinates R B)

lemma project_displaced (R : Chart) (W : Field R.n)
    (F : C(Field R.n×WilsonRegularOutput.Space R,ℝ)) (f : Noise R→ℝ)
    (hf : ∀B,F (W,B)=f (closedBallPiInclusion R.r B)) :
    project (oneProfile R).system.law (jointDensity (R.α*R.β) (centers R) (counterweight R))
      (jointDensity_pos (R.α*R.β) (centers R) (counterweight R) (counterweight_pos R)) F W=
        ∫B,f B ∂posteriorLaw R W := by
  rw [posterior_integral]
  dsimp only [Profile.system,SU2WilsonSmallField.Spatial.FiniteRangeGibbs.Field] at *
  change (∫B,jointDensity _ _ _ (W,B)*F (W,B) ∂(oneProfile R).system.law)/
    (∫B,jointDensity _ _ _ (W,B) ∂(oneProfile R).system.law)=_
  dsimp only [Profile.system,SU2WilsonSmallField.Spatial.FiniteRangeGibbs.Field] at *
  simp_rw [joint_displaced,hf,mul_comm]

lemma completeScore_displaced (R : Chart) (W : Field R.n) (a : Link 4 R.n→Frame)
    (c : Link 4 R.n→ℝ) (B : WilsonRegularOutput.Space R) :
    completeScore (R.α*R.β) (centers R) a c (W,B)=
      posteriorScore R W a c (closedBallPiInclusion R.r B) := by
  simp only [completeScore,ContinuousMap.coe_mk,productScore,WilsonKernelOutputResponse.score,
    tangentPair,posteriorScore,meanPair,centers,coordinates,mul_sum]
  apply sum_congr rfl
  intro l _
  ring

lemma completeContact_displaced (R : Chart) (W : Field R.n)
    (c : Link 4 R.n→ℝ) (B : WilsonRegularOutput.Space R) :
    completeContact (R.α*R.β) (centers R) c (W,B)=
      posteriorContact R W c (closedBallPiInclusion R.r B) := rfl

lemma output_curvature_identity (R : Chart) (W : Field R.n)
    (a : Link 4 R.n→Frame) (c : Link 4 R.n→ℝ) :
    deriv (deriv (fun t=>-Real.log (outputRatio R (rotation a c t W)))) 0=
      (∫B,posteriorContact R W c B ∂posteriorLaw R W)-
        _root_.ProbabilityTheory.variance (posteriorScore R W a c) (posteriorLaw R W) := by
  have hi := generated_curvature_identity (X:=WilsonRegularOutput.Space R)
    (oneProfile R).system.law (R.α*R.β) (centers R) (counterweight R) (counterweight_pos R) a c W
  change deriv (deriv (fun t=>-Real.log (outputRatio R (rotation a c t W)))) 0=_ at hi
  rw [hi,project_displaced R W _ _ (completeContact_displaced R W c)]
  congr 1
  let := posteriorLaw_probability R W
  have hLp : MemLp (posteriorScore R W a c) 2 (posteriorLaw R W) :=
    memLp_tilted_ball R.r (fun B=>-posteriorHamiltonian R W B) _
      (posteriorScore_smooth R W a c).continuous 2
  rw [_root_.ProbabilityTheory.variance_eq_sub hLp]
  change WilsonBlockElimination.project _ _ _ (_ * _) W-
    WilsonBlockElimination.project _ _ _ _ W*WilsonBlockElimination.project _ _ _ _ W=_
  rw [project_displaced R W _ (fun B=>posteriorScore R W a c B*posteriorScore R W a c B)
    (by intro B;exact congrArg (fun x : ℝ=>x*x) (completeScore_displaced R W a c B)),
    project_displaced R W _ _ (completeScore_displaced R W a c)]
  simp only [pow_two,Pi.mul_apply]

/-- Genuine output curvature throughout a neighborhood, for a single fixed input law. -/
theorem output_curvature_lower (R : Chart) {r δ : ℝ} (hr : 0≤r) (hr1 : r≤1) (hδ : 0≤δ)
    (hδsmall : δ≤centerGap/2304) (hradius : 2*R.r≤r)
    (herror : 2*jointError R r δ≤R.β*centerGap/2)
    (W : Field R.n) (hW : ∀l,‖quaternion (R.retained l)-quaternion (W l)‖≤δ)
    (hb : ∀i∉R.region,‖R.exterior i‖≤r)
    (a : Link 4 R.n→Frame) (c : Link 4 R.n→ℝ) :
    schur R a c-jointError R r δ*(1+128/centerGap^2)*(∑l,c l^2)≤
      deriv (deriv (fun t=>-Real.log (outputRatio R (rotation a c t W)))) 0 := by
  rw [output_curvature_identity]
  exact signed_lower_counting R hr hr1 hδ hδsmall hradius herror W hW hb a c


/-- One-step geometric constant, independent of volume and retained fields. -/
def thermalJointConstant : ℝ := completionBudget+1248

lemma thermalJointConstant_pos : 0<thermalJointConstant := by
  unfold thermalJointConstant
  positivity [completionBudget_pos]

lemma jointError_thermal (R : Chart) {θ : ℝ} (hcutoff : R.cutoff≤θ) :
    jointError R θ θ≤R.β*thermalJointConstant*θ := by
  have h := mul_le_mul_of_nonneg_left hcutoff
    (show 0≤R.β*completionBudget by positivity [R.coupling,completionBudget_pos])
  unfold jointError thermalJointConstant
  nlinarith only [h]

/-- Fixed chart tolerance chosen before coupling, volume and retained data. -/
def thermalTolerance (ε : ℝ) : ℝ :=
  min 1 (min (centerGap/2304) (min (centerGap/(4*thermalJointConstant))
    (ε/(thermalJointConstant*(1+128/centerGap^2)))))

lemma thermalTolerance_pos {ε : ℝ} (hε : 0<ε) : 0<thermalTolerance ε := by
  unfold thermalTolerance
  positivity [centerGap_pos,thermalJointConstant_pos]

/-- An explicit sufficient coupling floor for any prescribed additive error. -/
def fixedChartThreshold (p ε : ℝ) : ℝ := max 1 ((p/thermalTolerance ε)^2)

lemma thermal_scale_le {p ε : ℝ} (hp : 0≤p) (hε : 0<ε) (R : Chart)
    (hβ : fixedChartThreshold p ε≤R.β) :
    p/Real.sqrt R.β≤thermalTolerance ε := by
  have ht : 0<Real.sqrt R.β := Real.sqrt_pos.mpr (by linarith [R.coupling])
  unfold fixedChartThreshold at hβ
  have hsq := Real.sqrt_le_sqrt ((le_max_right 1 ((p/thermalTolerance ε)^2)).trans hβ)
  rw [Real.sqrt_sq (div_nonneg hp (thermalTolerance_pos hε).le)] at hsq
  exact (div_le_iff₀ ht).mpr (by
    have hh := (div_le_iff₀ (thermalTolerance_pos hε)).mp hsq
    linarith only [hh])

/-- Thermal chart-wide curvature control with constants fixed before the volume.
The integration chart and prior are fixed as the output W varies. -/
theorem output_curvature_lower_thermal {p ε : ℝ} (hp : 0≤p) (hε : 0<ε)
    (R : Chart) (hβ : fixedChartThreshold p ε≤R.β)
    (hcutoff : R.cutoff≤p/Real.sqrt R.β) (hradius : 2*R.r≤p/Real.sqrt R.β)
    (hb : ∀i∉R.region,‖R.exterior i‖≤p/Real.sqrt R.β)
    (W : Field R.n) (hW : ∀l,‖quaternion (R.retained l)-quaternion (W l)‖≤p/Real.sqrt R.β)
    (a : Link 4 R.n→Frame) (c : Link 4 R.n→ℝ) :
    schur R a c-ε*R.β*(∑l,c l^2)≤
      deriv (deriv (fun t=>-Real.log (outputRatio R (rotation a c t W)))) 0 := by
  let θ := p/Real.sqrt R.β
  have hθ : 0≤θ := div_nonneg hp (Real.sqrt_nonneg _)
  have ht := thermal_scale_le hp hε R hβ
  have h1 : θ≤1 := ht.trans (min_le_left _ _)
  have hδ : θ≤centerGap/2304 := ht.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hκ : θ≤centerGap/(4*thermalJointConstant) :=
    ht.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hεθ : θ≤ε/(thermalJointConstant*(1+128/centerGap^2)) :=
    ht.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hβ0 : 0≤R.β := by linarith [R.coupling]
  have he := jointError_thermal R hcutoff
  have hsmall : 2*jointError R θ θ≤R.β*centerGap/2 := by
    have hk := (le_div_iff₀ (mul_pos (by norm_num) thermalJointConstant_pos)).mp hκ
    have hh := mul_le_mul_of_nonneg_left hk hβ0
    nlinarith only [hh,he]
  have hh := output_curvature_lower R hθ h1 hθ hδ hradius hsmall W hW hb a c
  apply le_trans ?_ hh
  have hQ : 0≤1+128/centerGap^2 := by positivity
  have hM : 0≤∑l,c l^2 := sum_nonneg (fun _ _=>sq_nonneg _)
  have hk := (le_div_iff₀ (mul_pos thermalJointConstant_pos (by positivity))).mp hεθ
  have hcoeff : jointError R θ θ*(1+128/centerGap^2)≤ε*R.β := by
    have hA := mul_le_mul_of_nonneg_right he hQ
    have hB := mul_le_mul_of_nonneg_left hk hβ0
    nlinarith only [hA,hB]
  exact sub_le_sub_left (mul_le_mul_of_nonneg_right hcoeff hM) _

end Mettapedia.QuantumTheory.YangMills.WilsonFixedChartSchur
