import Mettapedia.QuantumTheory.YangMills.SU2WilsonAveragedLimit
import Mettapedia.QuantumTheory.YangMills.WilsonBoundaryResponse
import Mettapedia.QuantumTheory.YangMills.WilsonPhysicalConvexity

/-!
# Kinetic response at a homogeneous noncommuting field

The two rotations have independent axes. The fourth derivative of the
actual log density reduces to a covariance in the unperturbed conditional
history law. Both squared scores and the individual second derivatives
of the log kernels enter the marks.
-/

noncomputable section
set_option autoImplicit false

open MeasureTheory Finset
open scoped RealInnerProductSpace Quaternion

namespace Mettapedia.QuantumTheory.YangMills.WilsonGeneratedKinetic

open WilsonBlockElimination

def mixed (f : ℝ → ℝ → ℝ) : ℝ :=
  deriv (deriv (fun y => deriv (deriv (fun x => f x y)) 0)) 0

section Logarithm

variable {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ]

def tilt (A B : C(X, ℝ)) (t : ℝ) : C(X, ℝ) :=
  ⟨fun u => Real.exp ((Real.cos t - 1)*A u + Real.sin t*B u), by fun_prop⟩

omit [CompactSpace X] [MeasurableSpace X] [BorelSpace X] in
@[simp] lemma tilt_zero (A B : C(X, ℝ)) (u : X) : tilt A B 0 u = 1 := by
  simp [tilt]

omit [CompactSpace X] [MeasurableSpace X] [BorelSpace X] in
lemma tilt_pos (A B : C(X, ℝ)) (t : ℝ) (u : X) : 0 < tilt A B t u := Real.exp_pos _

def tiltedIntegral (W A B : C(X, ℝ)) (t : ℝ) : ℝ := ∫ u, W u * tilt A B t u ∂μ

omit [CompactSpace X] [BorelSpace X] [IsProbabilityMeasure μ] in
@[simp] lemma integral_zero (W A B : C(X, ℝ)) :
    tiltedIntegral μ W A B 0 = ∫ u, W u ∂μ := by simp [tiltedIntegral]

def contact (A B : C(X, ℝ)) : C(X, ℝ) := B*B-A

private def slope (A B : C(X, ℝ)) (t : ℝ) (u : X) :=
  -Real.sin t * A u + Real.cos t * B u

omit [CompactSpace X] [MeasurableSpace X] [BorelSpace X] in
private lemma tilt_deriv (A B : C(X, ℝ)) (t : ℝ) (u : X) :
    HasDerivAt (fun s => tilt A B s u) (tilt A B t u * slope A B t u) t :=
  ((((Real.hasDerivAt_cos t).sub_const 1).mul_const (A u)).add
    ((Real.hasDerivAt_sin t).mul_const (B u))).exp

variable [Nonempty X]

lemma integral_deriv (W A B : C(X, ℝ)) (t : ℝ) :
    HasDerivAt (tiltedIntegral μ W A B)
      (∫ u, W u * (tilt A B t u * slope A B t u) ∂μ) t := by
  apply Mettapedia.Analysis.CompactMeanContinuousRate.hasDerivAt_integral_of_continuous μ
    (fun s u => W u * tilt A B s u)
    (fun s u => W u * (tilt A B s u * slope A B s u))
  · simp only [Function.uncurry_def, tilt, ContinuousMap.coe_mk]
    fun_prop
  · simp only [Function.uncurry_def, tilt, ContinuousMap.coe_mk, slope]
    fun_prop
  · exact fun s u => (tilt_deriv A B s u).const_mul (W u)

lemma integral_second (W A B : C(X, ℝ)) :
    HasDerivAt (deriv (tiltedIntegral μ W A B))
      (∫ u, W u * contact A B u ∂μ) 0 := by
  rw [show deriv (tiltedIntegral μ W A B) =
    (fun s => ∫ u, W u * (tilt A B s u * slope A B s u) ∂μ) from
      funext fun s => (integral_deriv μ W A B s).deriv]
  let d (s : ℝ) (u : X) := W u * (tilt A B s u * slope A B s u * slope A B s u +
    tilt A B s u * (-Real.cos s * A u + -Real.sin s * B u))
  have hd : ∀ u, W u * contact A B u = d 0 u := by simp [d, contact, slope, sub_eq_add_neg]
  simp_rw [hd]
  apply Mettapedia.Analysis.CompactMeanContinuousRate.hasDerivAt_integral_of_continuous μ
    (fun s u => W u * (tilt A B s u * slope A B s u)) d
  · simp only [Function.uncurry_def, tilt, ContinuousMap.coe_mk, slope]
    fun_prop
  · simp only [Function.uncurry_def, d, tilt, ContinuousMap.coe_mk, slope]
    fun_prop
  intro s u
  exact ((tilt_deriv A B s u).mul
    (((Real.hasDerivAt_sin s).neg.mul_const (A u)).add
      ((Real.hasDerivAt_cos s).mul_const (B u)))).const_mul (W u)

private lemma zero_of_even {f : ℝ → ℝ} {a : ℝ} (hd : HasDerivAt f a 0)
    (h : ∀ x, f (-x) = f x) : a = 0 := by
  have hn := (show HasDerivAt f a (-0) from by simpa using hd).scomp 0
    (hasDerivAt_id' (0:ℝ)).neg
  have he : a = -1 • a := hd.unique (by
    simpa [Function.comp_def, h] using hn)
  norm_num at he
  linarith

lemma log_second (W A B : C(X, ℝ)) (hW : ∀ u, 0 < W u)
    (he : ∀ x, tiltedIntegral μ W A B (-x) = tiltedIntegral μ W A B x) :
    deriv (deriv (fun x => Real.log (tiltedIntegral μ W A B x))) 0 =
      expectation μ W (contact A B) := by
  let f := tiltedIntegral μ W A B
  have hp (x : ℝ) : f x ≠ 0 :=
    (partition_pos μ (W * tilt A B x) fun u => mul_pos (hW u) (tilt_pos _ _ _ _)).ne'
  have hf (x : ℝ) : HasDerivAt f (deriv f x) x :=
    (integral_deriv μ W A B x).differentiableAt.hasDerivAt
  have hz : deriv f 0 = 0 := zero_of_even (hf 0) he
  have hd : deriv (fun x => Real.log (f x)) = fun x => deriv f x / f x :=
    funext fun x => ((hf x).log (hp x)).deriv
  change deriv (deriv (fun x => Real.log (f x))) 0 = _
  rw [hd]
  have hs : HasDerivAt (deriv f) (∫ u, W u * contact A B u ∂μ) 0 :=
    integral_second μ W A B
  change deriv (deriv f / f) 0 = _
  rw [(hs.div (hf 0) (hp 0)).deriv, hz]
  simp only [zero_mul, sub_zero]
  have hw : f 0 = ∫ u, W u ∂μ := integral_zero μ W A B
  rw [expectation, ← hw]
  field_simp [hp 0]

lemma ratio_second (W G A B : C(X, ℝ)) (hW : ∀ u, 0 < W u)
    (he : ∀ x, tiltedIntegral μ W A B (-x) = tiltedIntegral μ W A B x) :
    deriv (deriv (fun x => tiltedIntegral μ (W*G) A B x / tiltedIntegral μ W A B x)) 0 =
      covariance μ W G (contact A B) := by
  let f := tiltedIntegral μ W A B
  let h := tiltedIntegral μ (W*G) A B
  have hp (x : ℝ) : f x ≠ 0 :=
    (partition_pos μ (W * tilt A B x) fun u => mul_pos (hW u) (tilt_pos _ _ _ _)).ne'
  have hf (x : ℝ) : HasDerivAt f (deriv f x) x :=
    (integral_deriv μ W A B x).differentiableAt.hasDerivAt
  have hh (x : ℝ) : HasDerivAt h (deriv h x) x :=
    (integral_deriv μ (W*G) A B x).differentiableAt.hasDerivAt
  have hz : deriv f 0 = 0 := zero_of_even (hf 0) he
  have hd : deriv (fun x => h x / f x) =
      fun x => (deriv h x * f x - h x * deriv f x) / f x ^ 2 :=
    funext fun x => ((hh x).div (hf x) (hp x)).deriv
  have hs : HasDerivAt (deriv f) (∫ u, W u * contact A B u ∂μ) 0 := integral_second μ W A B
  have ht : HasDerivAt (deriv h) (∫ u, W u * G u * contact A B u ∂μ) 0 :=
    integral_second μ (W*G) A B
  have hc := (((ht.mul (hf 0)).sub ((hh 0).mul hs)).div ((hf 0).pow 2)
    (pow_ne_zero 2 (hp 0))).deriv
  change deriv (deriv (fun x => h x / f x)) 0 = _
  rw [hd]
  change deriv ((deriv h * f - h * deriv f) / f ^ 2) 0 = _
  rw [hc]
  simp only [Pi.pow_apply, hz]
  have hw : f 0 = ∫ u, W u ∂μ := integral_zero μ W A B
  have hg : h 0 = ∫ u, W u * G u ∂μ := integral_zero μ (W*G) A B
  simp only [covariance, expectation, ContinuousMap.mul_apply, ← hw, ← hg, mul_assoc]
  field_simp [hp 0]
  ring

theorem mixed_log (W A B C D : C(X, ℝ)) (hW : ∀ u, 0 < W u)
    (Z : ℝ → ℝ → ℝ)
    (hZ : ∀ x y, Z x y = ∫ u, W u * tilt C D y u * tilt A B x u ∂μ)
    (hx : ∀ x y, Z (-x) y = Z x y) (hy : ∀ y, Z 0 (-y) = Z 0 y) :
    mixed (fun x y => Real.log (Z x y)) = covariance μ W (contact A B) (contact C D) := by
  have he (y : ℝ) : tiltedIntegral μ W C D (-y) = tiltedIntegral μ W C D y := by
    simpa only [hZ, tilt_zero, mul_one, tiltedIntegral] using hy y
  have ht (y : ℝ) :
      deriv (deriv (fun x => Real.log (Z x y))) 0 =
        tiltedIntegral μ (W * contact A B) C D y / tiltedIntegral μ W C D y := by
    have hz (x : ℝ) : Z x y = tiltedIntegral μ (W * tilt C D y) A B x := hZ x y
    simp_rw [hz]
    rw [log_second μ _ A B (fun u => mul_pos (hW u) (tilt_pos _ _ _ _))
      (fun x => by rw [← hz, ← hz, hx])]
    simp only [expectation, tiltedIntegral, ContinuousMap.mul_apply, mul_right_comm]
  unfold mixed
  simp_rw [ht]
  exact ratio_second μ W _ C D hW he

end Logarithm

open SU2WilsonBlockPilot SU2WilsonCoordinates SU2WilsonQuarticModes
open WilsonPhysicalConvexity SU2WilsonAveragedBlock SU2WilsonAveragedKernel
open WilsonDyadicGeometry StrongCouplingCrossing SU2WilsonAveragedPaths

def background (n : ℕ) (x y : ℝ) : Field n := fun l =>
  if l.2 = 0 then expChart (colorAxis 2 x) else
  if l.2 = 1 then expChart (colorAxis 1 y) else 1

/-- Angles are per link. The factor eight is the product of the two
factorials and the normalization of the quaternion commutator. -/
def coefficient (n : ℕ) (W : C(Field n, ℝ)) : ℝ :=
  -mixed (fun x y => Real.log (W (background n x y))) / (8 * (n + 3 : ℝ)^4)

lemma action (n : ℕ) (x y : ℝ) :
    SU2WilsonAssembly.ScaleTwo.totalAction n (background n x y) =
      (n + 3 : ℝ)^4 * (2 * Real.sin x ^ 2 * Real.sin y ^ 2) := by
  let a := (x+y)/2
  let t := (x-y)/2
  have hx : a+t=x := by unfold a t; ring
  have hy : a-t=y := by unfold a t; ring
  have hp : background n x y = profileField n a t (fun _ => 1) := by
    funext l
    simp only [background, profileField, profileLogField, mul_one, hx, hy]
    split_ifs <;> simp
  have hr := balanced_commutator a t
  rw [hx, hy, rectangular_commutator] at hr
  rw [hp, profile_action]
  simp only [mul_one, sub_self, mul_zero, Real.cos_zero, add_zero, ← hr, sum_const, card_univ,
    ZMod.card, nsmul_eq_mul]
  push_cast
  ring

private lemma sine_second (a : ℝ) :
    deriv (deriv (fun x => a * Real.sin x ^ 2)) 0 = 2*a := by
  have hd : deriv (fun x => a * Real.sin x ^ 2) =
      (fun x => a * (2 * Real.sin x * Real.cos x)) := by
    funext x
    simp
  rw [hd]
  simp [mul_comm]

theorem bare (n : ℕ) (β : ℝ) (W : C(Field n, ℝ))
    (hW : ∀ U, W U = Real.exp (-β * SU2WilsonAssembly.ScaleTwo.totalAction n U)) :
    coefficient n W = β := by
  unfold coefficient mixed
  simp_rw [hW, Real.log_exp, action]
  have hx (y : ℝ) : deriv (deriv (fun x =>
      -β * ((n + 3 : ℝ)^4 * (2 * Real.sin x ^ 2 * Real.sin y ^ 2)))) 0 =
      (-4 * β * (n + 3 : ℝ)^4) * Real.sin y ^ 2 := by
    rw [show (fun x => -β * ((n + 3 : ℝ)^4 * (2 * Real.sin x ^ 2 * Real.sin y ^ 2))) =
        (fun x => (-2 * β * (n + 3 : ℝ)^4 * Real.sin y ^ 2) * Real.sin x ^ 2) by
           funext x; ring, sine_second]
    ring
  simp_rw [hx, sine_second]
  field_simp
  ring

theorem wilson_zero (n : ℕ) (β : ℝ) :
    coefficient n (WilsonLocalResponse.realDensity (SU2BoundaryResponse.model n univ)
      (SU2BoundaryResponse.model_continuous n univ) β) = β := by
  apply bare _ β
  intro U
  change (∏ p, Real.exp (-β * potential ((SU2BoundaryResponse.model n univ).φ p) p U)) = _
  rw [← Real.exp_sum, SU2WilsonAssembly.ScaleTwo.totalAction_apply, mul_sum]
  simp only [SU2BoundaryResponse.model, InhomogeneousWilsonCrossing.Model.masked,
    Finset.mem_univ, ite_true, potential, SU2BoundaryResponse.plaquetteEnergy, ContinuousMap.coe_mk]

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

lemma gauge_neg_x (n : ℕ) (x y : ℝ) :
    gaugeAct (fun _ => expChart (colorAxis 1 (Real.pi/2))) (background n x y) =
      background n (-x) y := by
  funext l
  simp only [WilsonDyadicGeometry.gaugeAct, background]
  split_ifs
  · apply quaternion_injective
    rw [quaternion_mul, quaternion_mul, SU2WilsonAveragedLinearization.quaternion_inv_star,
      quaternion_axis1_all, quaternion_axis2_all, quaternion_axis2_all]
    apply Quaternion.ext <;> simp
  · apply quaternion_injective
    rw [quaternion_mul, quaternion_mul, SU2WilsonAveragedLinearization.quaternion_inv_star,
      quaternion_axis1_all, quaternion_axis1_all]
    apply Quaternion.ext <;> simp
  · simp

lemma gauge_neg_y (n : ℕ) (x y : ℝ) :
    gaugeAct (fun _ => expChart (colorAxis 2 (Real.pi/2))) (background n x y) =
      background n x (-y) := by
  funext l
  simp only [WilsonDyadicGeometry.gaugeAct, background]
  split_ifs
  · apply quaternion_injective
    rw [quaternion_mul, quaternion_mul, SU2WilsonAveragedLinearization.quaternion_inv_star,
      quaternion_axis2_all, quaternion_axis2_all]
    apply Quaternion.ext <;> simp
  · apply quaternion_injective
    rw [quaternion_mul, quaternion_mul, SU2WilsonAveragedLinearization.quaternion_inv_star,
      quaternion_axis2_all, quaternion_axis1_all, quaternion_axis1_all]
    apply Quaternion.ext <;> simp
  · simp

open SU2WilsonAveragedLaplace

/-- Field entering the last kernel. All previous links are still integrated. -/
def incoming (n : ℕ) : (j : ℕ) → History n j → Field (doubleIndex n)
  | 0, u => u
  | j+1, h => incoming n j h.2

@[fun_prop] lemma incoming_continuous (n j : ℕ) : Continuous (incoming n j) := by
  induction j with
  | zero => exact continuous_id
  | succ j ih => exact ih.comp continuous_snd

def score (n : ℕ) (s : ℝ) (i : Fin 4) (q : ℍ) (U : Field (doubleIndex n)) :=
  ∑ l : Link 4 n, if l.2 = i then s * ⟪q,mean U l⟫ else 0

def probe (n j : ℕ) (s : ℝ) (i : Fin 4) (q : ℍ) : C(History n j, ℝ) :=
  ⟨fun h => score n s i q (incoming n j h), by
    unfold score
    apply continuous_finsetSum
    intro l _
    split_ifs
    · have hq : Continuous (fun _ : History n j => q) := continuous_const
      have hm := (continuous_mean l).comp (incoming_continuous n j)
      exact continuous_const.mul (hq.inner hm)
    · exact continuous_const⟩

def unitI : ℍ := ⟨0,1,0,0⟩
def unitJ : ℍ := ⟨0,0,1,0⟩

def horizontal (n j : ℕ) (s : ℝ) (x : ℝ) :=
  tilt (probe n j s 0 1) (probe n j s 0 unitI) x

def vertical (n j : ℕ) (s : ℝ) (y : ℝ) :=
  tilt (probe n j s 1 1) (probe n j s 1 unitJ) y

lemma angle_pair (n : ℕ) (l : Link 4 n) (x y : ℝ) (q : ℍ) :
    pairing (background n x y l) q = pairing 1 q +
      (if l.2 = 1 then (Real.cos y - 1)*⟪(1:ℍ),q⟫ +
        Real.sin y*⟪unitJ,q⟫ else 0) +
      (if l.2 = 0 then (Real.cos x - 1)*⟪(1:ℍ),q⟫ +
        Real.sin x*⟪unitI,q⟫ else 0) := by
  simp only [background]
  split_ifs with h k
  all_goals try omega
  all_goals simp only [pairing_eq_re, quaternion_axis1_all, quaternion_axis2_all,
    quaternion_one, Quaternion.inner_def, Quaternion.re_mul, Quaternion.re_one,
    Quaternion.imI_one, Quaternion.imJ_one, Quaternion.imK_one, unitI, unitJ]
  all_goals ring

set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true

lemma rho_factor (s : ℝ) (q : ℍ) (v : SU2) :
    rho s q v = rho s q 1 * Real.exp (s * (pairing v q - pairing 1 q)) := by
  simp only [rho, weight, ContinuousMap.coe_mk]
  rw [div_mul_eq_mul_div, ← Real.exp_add, mul_sub, add_sub_cancel]

def logRatio (n : ℕ) (s : ℝ) (i : Fin 4) (q : ℍ) (t : ℝ) (U : Field (doubleIndex n)) :=
  (Real.cos t - 1) * score n s i 1 U + Real.sin t * score n s i q U

lemma sum_ratio (n : ℕ) (s x y : ℝ) (U : Field (doubleIndex n)) :
    ∑ l : Link 4 n, s * (pairing (background n x y l) (mean U l) - pairing 1 (mean U l)) =
      logRatio n s 1 unitJ y U + logRatio n s 0 unitI x U := by
  simp only [logRatio, score, Finset.mul_sum, ← sum_add_distrib]
  apply sum_congr rfl
  intro l _
  rw [angle_pair]
  split_ifs <;> ring

lemma block_factor (n : ℕ) (s x y : ℝ) (U : Field (doubleIndex n)) :
    density n s (background n x y, U) =
      density n s (1, U) * vertical n 0 s y U * horizontal n 0 s x U := by
  change (∏ l : Link 4 n, rho s (mean U l) (background n x y l)) =
    (∏ l : Link 4 n, rho s (mean U l) 1) * Real.exp (logRatio n s 1 unitJ y U) *
      Real.exp (logRatio n s 0 unitI x U)
  rw [mul_assoc, ← Real.exp_add, ← sum_ratio, Real.exp_sum, ← prod_mul_distrib]
  exact prod_congr rfl fun _ _ => rho_factor _ _ _

lemma history_factor (n : ℕ) (s x y : ℝ) (j : ℕ) (h : History n j) :
    historyKernel n s j (background n x y,h) =
      historyKernel n s j (1,h) * vertical n j s y h * horizontal n j s x h := by
  induction j with
  | zero => exact block_factor n s x y h
  | succ j ih =>
    let D := density (scaleIndex n (j+1)) s (finestField n j h.2, h.1)
    change D * historyKernel n s j (background n x y,h.2) =
      D * historyKernel n s j (1,h.2) * vertical n j s y h.2 * horizontal n j s x h.2
    rw [ih, ← mul_assoc, ← mul_assoc]

private lemma nonempty_history (n j : ℕ) : Nonempty (History n j) := by
  induction j with
  | zero => exact ⟨(1 : Field (doubleIndex n))⟩
  | succ k ih => exact ⟨((1 : Field (scaleIndex n (k+2))), Classical.choice ih)⟩

/-- Weight at the identity output relative to the product Haar history. -/
def joint (n j : ℕ) (s : ℝ) (W : C(Field (scaleIndex n (j+1)), ℝ)) :
    C(History n j, ℝ) :=
  ⟨fun h => W (finestField n j h) * historyKernel n s j (1,h),
    (W.continuous.comp (continuous_finestField n j)).mul
      ((historyKernel n s j).continuous.comp (continuous_const.prodMk continuous_id))⟩

def firstMark (n j : ℕ) (s : ℝ) := contact (probe n j s 0 1) (probe n j s 0 unitI)

def secondMark (n j : ℕ) (s : ℝ) := contact (probe n j s 1 1) (probe n j s 1 unitJ)

theorem chain (n j : ℕ) (s : ℝ) (W : C(Field (scaleIndex n (j+1)), ℝ))
    (hW : ∀ U, 0 < W U)
    (hg : ∀ g U, W (WilsonDyadicGeometry.gaugeAct g U) = W U) :
    coefficient n (SU2WilsonAveragedChain.density n s (j+1) W) =
      -covariance (historyMeasure n j) (joint n j s W)
        (firstMark n j s) (secondMark n j s) / (8 * (n + 3 : ℝ)^4) := by
  let Z (x y : ℝ) := SU2WilsonAveragedChain.density n s (j+1) W (background n x y)
  have he (x y : ℝ) : Z x y =
      ∫ h, joint n j s W h * vertical n j s y h * horizontal n j s x h ∂historyMeasure n j := by
    unfold Z
    rw [← integral_historyKernel]
    apply integral_congr_ae
    filter_upwards with h
    rw [history_factor]
    simp only [joint, ContinuousMap.coe_mk, mul_assoc]
  have hx (x y : ℝ) : Z (-x) y = Z x y := by
    unfold Z
    rw [← gauge_neg_x]
    exact SU2WilsonAveragedGauge.chain_density_gauge n s (j+1) W hg _ _
  have hy (y : ℝ) : Z 0 (-y) = Z 0 y := by
    unfold Z
    rw [← gauge_neg_y]
    exact SU2WilsonAveragedGauge.chain_density_gauge n s (j+1) W hg _ _
  have hpos (u) : 0 < joint n j s W u := mul_pos (hW _) (historyKernel_pos _ _ _ _)
  have : Nonempty (History n j) := nonempty_history n j
  exact congrArg (fun r : ℝ => -r / (8 * (n+3:ℝ)^4))
    (mixed_log (historyMeasure n j) (joint n j s W)
      (probe n j s 0 1) (probe n j s 0 unitI) (probe n j s 1 1) (probe n j s 1 unitJ)
      hpos Z he hx hy)

theorem wilson (n j : ℕ) (β : ℝ) :
    coefficient n (SU2WilsonAveragedChain.density n (4*β) (j+1)
      (wilsonDensity (scaleIndex n j) β)) =
      -covariance (historyMeasure n j) (joint n j (4*β) (wilsonDensity (scaleIndex n j) β))
        (firstMark n j (4*β)) (secondMark n j (4*β)) / (8 * (n + 3 : ℝ)^4) :=
  chain n j (4*β) _ (wilsonDensity_pos _ _)
    (fun g U => SU2WilsonAssembly.ScaleTwo.fineDensity_gauge _ _ g U)

end Mettapedia.QuantumTheory.YangMills.WilsonGeneratedKinetic
