import Mettapedia.QuantumTheory.YangMills.WilsonExterior
import Mettapedia.QuantumTheory.YangMills.SU2WilsonAveragedNormalizerExtraction

/-!
# Thermal variations away from marked Wilson plaquettes

This develops the motion test for the normalized SU(2) kernel.
The expansion retains its full radial correction and the ordered
quaternion product. The coefficients of the linear terms can diverge
with the coupling. Only the quadratic terms have to converge.

In a frame with identity readout the one-link estimate is uniform as
the mean approaches any compact interval in (0,1]. It allows a bounded
second-order displacement of the mean and assumes no rate of approach
to that interval relative to the thermal width.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
open Finset Filter Real MeasureTheory
open scoped Quaternion Topology InnerProductSpace

namespace Mettapedia.QuantumTheory.YangMills.WilsonExterior
open SU2WilsonBlockPilot SU2WilsonCoordinates SU2WilsonBlockIntegration
open SU2WilsonAveragedKernel
namespace Readout
open WilsonDyadicGeometry SU2WilsonAveragedBlock WilsonSignedPatch
open WilsonBlockElimination (normalizedLaw integral_normalizedLaw isProbabilityMeasure_normalizedLaw)
open WilsonKernelOutputResponse (Frame tangentPair pairing_flow flow continuous_flow generator)
open StrongCouplingCrossing (Link Site step)
open SU2WilsonAveragedPaths (mean norm_mean_le)
open SU2WilsonAveragedClassical (kernelCorrection relativeKernelCost)
variable {n : ℕ}

open SU2WilsonAveragedNormalizer (radialRemainder relativeKernelCost_eq)
open SU2WilsonAveragedNormalizerExtraction (radial_log_error)

/-- Slope of the norm over a quaternion increment g • A, before
multiplication by g. This formula extends to g = 0 away from the pole. -/
def normSlope (g : ℝ) (M A : ℍ) : ℝ :=
  (2*⟪M,A⟫_ℝ + g*‖A‖^2) / (‖M + g • A‖ + ‖M‖)

lemma normSlope_sq (g : ℝ) (M A : ℍ) :
    ‖M + g • A‖^2 = ‖M‖^2 + 2*g*⟪M,A⟫_ℝ + g^2*‖A‖^2 := by
  rw [norm_add_sq_real,real_inner_smul_right,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs]
  ring

lemma normSlope_eq {g : ℝ} {M : ℍ} (hm : 0 < ‖M‖) (A : ℍ) :
    ‖M + g • A‖ - ‖M‖ = g * normSlope g M A := by
  have hh : 0 < ‖M+g • A‖+‖M‖ := add_pos_of_nonneg_of_pos (norm_nonneg _) hm
  rw [normSlope,← mul_div_assoc,eq_div_iff hh.ne',mul_comm (_-_),← sq_sub_sq, normSlope_sq]
  ring

def softSlope (M A : ℍ) := ⟪M,A⟫_ℝ/‖M‖ - ⟪(1:ℍ),A⟫_ℝ

def softSecond (g : ℝ) (M B T : ℍ) :=
  let A := B + g • T
  softSlope M T + (‖A‖^2 - normSlope g M A ^ 2) / (2*‖M‖)

/-- Exact Taylor identity with the radial component subtracted. -/
theorem penalty_motion {M : ℍ} (hm : 0 < ‖M‖) (g : ℝ) (B T : ℍ) :
    let N := M + g • (B + g • T)
    (‖N‖ - pairing 1 N) - (‖M‖ - pairing 1 M) =
      g * softSlope M B + g^2 * softSecond g M B T := by
  let A := B + g • T
  have he : ‖M + g • A‖ - ‖M‖ = g * (⟪M,A⟫_ℝ/‖M‖) +
      g^2*((‖A‖^2 - normSlope g M A ^ 2)/(2*‖M‖)) := by
    have h := congrArg (fun x : ℝ => x^2) (normSlope_eq (g := g) hm A)
    field_simp
    linarith only [normSlope_sq g M A,h]
  dsimp only [pairing,softSecond,softSlope]
  dsimp only [A] at he
  rw [quaternion_one,inner_add_right,real_inner_smul_right,inner_add_right,real_inner_smul_right]
  rw [inner_add_right,real_inner_smul_right,add_div,mul_div_assoc] at he
  linarith only [he]

/-- Difference of the exact log kernel weights at readout one.
The only remaining terms are the two scalar radial corrections. -/
theorem log_motion {M : ℍ} (hm : 0 < ‖M‖) {β g : ℝ} (hb : β*g^2=1) (B T : ℍ) :
    let N := M + g • (B + g • T)
    log (rho (4*β) N 1) - log (rho (4*β) M 1) + 4/g*softSlope M B =
      -4*softSecond g M B T + radialRemainder (4*β) ‖M‖ - radialRemainder (4*β) ‖N‖ := by
  intro N
  have he := relativeKernelCost_eq (4*β) M 1
  have hf := relativeKernelCost_eq (4*β) N 1
  unfold relativeKernelCost at he hf
  have ht := penalty_motion hm g B T
  change (‖N‖ - pairing 1 N) - (‖M‖ - pairing 1 M) = _ at ht
  have hh := congrArg (fun x : ℝ => 4*β*x) ht
  have hn : g ≠ 0 := by intro h; simp [h] at hb
  have hx : 4/g=4*β*g := by field_simp; linarith only [hb]
  rw [hx]
  linarith only [he,hf,hh,congrArg (fun x : ℝ => 4*x*softSecond g M B T) hb]

lemma slope_real {D : ℝ} (hd : 0 < D) (A : ℍ) :
    softSlope (D • (1:ℍ)) A = 0 := by
  rw [softSlope,real_inner_smul_left,norm_smul,norm_one,mul_one,Real.norm_eq_abs,
    abs_of_pos hd,mul_div_cancel_left₀ _ hd.ne',sub_self]

lemma second_real {D : ℝ} (hd : 0 < D) (B T : ℍ) :
    softSecond 0 (D • (1:ℍ)) B T = (‖B‖^2 - ⟪(1:ℍ),B⟫_ℝ^2)/(2*D) := by
  simp only [softSecond,zero_smul,add_zero,slope_real hd,zero_add,normSlope,
    real_inner_smul_left,norm_smul,norm_one,mul_one,Real.norm_eq_abs,
    abs_of_pos hd,zero_mul]
  field_simp
  ring

lemma second_limit {D : ℝ} (hd : 0 < D) {u : ℕ → ℝ} {M B T : ℕ → ℍ} {b t : ℍ}
    (hu : Tendsto u atTop (𝓝 0)) (hm : Tendsto M atTop (𝓝 (D • (1:ℍ))))
    (hb : Tendsto B atTop (𝓝 b)) (ht : Tendsto T atTop (𝓝 t)) :
    Tendsto (fun j => softSecond (u j) (M j) (B j) (T j)) atTop
      (𝓝 ((‖b‖^2 - ⟪(1:ℍ),b⟫_ℝ^2)/(2*D))) := by
  rw [← second_real hd b t]
  have hn : 0 < ‖D • (1:ℍ)‖ := by simpa [norm_smul,abs_of_pos hd]
  have ha := hb.add (hu.smul ht)
  have hc := hm.add (hu.smul ha)
  have hr := (((hm.inner (𝕜 := ℝ) ha).const_mul 2).add (hu.mul (ha.norm.pow 2))).div
    (hc.norm.add hm.norm) (by simp only [zero_smul,add_zero]; positivity)
  have hs := ((hm.inner (𝕜 := ℝ) ht).div hm.norm hn.ne').sub
    ((tendsto_const_nhds (x := (1:ℍ))).inner (𝕜 := ℝ) ht)
  exact hs.add (((ha.norm.pow 2).sub (hr.pow 2)).div (hm.norm.const_mul 2) (by positivity))

lemma radial_limit {D : ℝ} (hd : 1/2 < D) {r β : ℕ → ℝ}
    (hβ : Tendsto β atTop atTop) (hr : Tendsto r atTop (𝓝 D))
    (hu : ∀ᶠ j in atTop, r j ≤ 1) :
    Tendsto (fun j => radialRemainder (4*β j) (r j)) atTop (𝓝 (-(3/2)*log D)) := by
  have hs := hβ.const_mul_atTop (show (0:ℝ)<4 by norm_num)
  have hh := ((tendsto_const_nhds (x := (256:ℝ))).div_atTop hs).mul
    ((tendsto_const_nhds (x := (1:ℝ))).sub hr)
  rw [zero_mul] at hh
  have hg : Tendsto (fun j => radialRemainder (4*β j) (r j)+(3/2)*log (r j)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_abs_tendsto_zero]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hh
      (Eventually.of_forall fun _ => abs_nonneg _) ?_
    filter_upwards [hs.eventually (eventually_gt_atTop 0),hr.eventually (lt_mem_nhds hd),hu]
      with j hj hj' hj''
    exact radial_log_error hj hj'.le hj''
  have hv := hg.sub ((hr.log (by linarith)).const_mul (3/2))
  rw [zero_sub,← neg_mul] at hv
  exact hv.congr' (Eventually.of_forall fun j => add_sub_cancel_right _ _)


/-- Exact change of radius for the cost of the normalizer. -/
theorem radial_step (s r d : ℝ) :
    radialRemainder s (r*d) = radialRemainder s r + radialRemainder (s*r) d := by
  simp only [radialRemainder,SU2WilsonAveragedHessian.radialZ_eq, mul_one, mul_assoc]
  ring

/-- The radial logarithm limit holds up to every fixed positive
radius. Factor a smaller radius into finitely many ratios to stay
inside the interval of the quantitative Ward bound. -/
theorem radial_positive {D : ℝ} (hd : 0 < D) {r β : ℕ → ℝ}
    (hβ : Tendsto β atTop atTop) (hr : Tendsto r atTop (𝓝 D))
    (hu : ∀ᶠ j in atTop, r j ≤ 1) :
    Tendsto (fun j => radialRemainder (4*β j) (r j)) atTop (𝓝 (-(3/2)*log D)) := by
  obtain ⟨k,hk⟩ := exists_pow_lt_of_lt_one hd (by norm_num : (3:ℝ)/4 < 1)
  induction k generalizing r β D with
  | zero =>
    rw [pow_zero] at hk
    exact radial_limit (by linarith only [hk]) hβ hr hu
  | succ k ih =>
    by_cases h : 1/2 < D
    · exact radial_limit h hβ hr hu
    have hc : (0:ℝ) < 3/4 := by norm_num
    have h₁ := radial_limit (by norm_num : (1:ℝ)/2 < 3/4) hβ tendsto_const_nhds
      (Eventually.of_forall fun _ => by norm_num)
    have h₂ := ih (div_pos hd hc) (hβ.atTop_mul_const hc) (hr.div_const (3/4))
      (hr.eventually (gt_mem_nhds (show D < 3/4 by linarith only [h])) |>.mono
        fun j hj => (div_le_one hc).mpr hj.le)
      ((lt_div_iff₀ hc).mpr (by rwa [← pow_succ]))
    have hg := h₁.add h₂
    rw [Real.log_div hd.ne' hc.ne',show -(3/2)*log (3/4) + -(3/2)*(log D - log (3/4)) =
      -(3/2)*log D by ring] at hg
    refine hg.congr fun j => ?_
    rw [← mul_assoc,←radial_step,mul_div_cancel₀ _ hc.ne']

/-- The measured kernel, including its radial normalization. Both means
are in the closed unit ball. A converging second-order term does not
affect the limit at a positive real mean. -/
theorem log_motion_limit {D : ℝ} (hd : 0 < D) {u β : ℕ → ℝ}
    {M B T N : ℕ → ℍ} {b t : ℍ}
    (hu : Tendsto u atTop (𝓝 0)) (hβ : Tendsto β atTop atTop)
    (hs : ∀ j, β j * (u j)^2 = 1)
    (hm : Tendsto M atTop (𝓝 (D • (1:ℍ))))
    (hb : Tendsto B atTop (𝓝 b)) (ht : Tendsto T atTop (𝓝 t))
    (he : ∀ j, N j = M j + u j • (B j + u j • T j))
    (hr : ∀ j, ‖M j‖ ≤ 1) (hr' : ∀ j, ‖N j‖ ≤ 1) :
    Tendsto (fun j => log (rho (4*β j) (N j) 1) - log (rho (4*β j) (M j) 1) +
        4/u j*softSlope (M j) (B j))
      atTop (𝓝 (-(2/D)*(‖b‖^2 - ⟪(1:ℍ),b⟫_ℝ^2))) := by
  have hp : 0 < D := hd
  have hh : ‖D • (1:ℍ)‖ = D := by simp [norm_smul,abs_of_pos hp]
  have hm' := hm.norm
  rw [hh] at hm'
  have hn := (hm.add (hu.smul (hb.add (hu.smul ht)))).norm
  simp only [← he,zero_smul,add_zero,hh] at hn
  have hv := (((second_limit hp hu hm hb ht).const_mul (-4)).add
    (radial_positive hd hβ hm' (Eventually.of_forall hr))).sub
    (radial_positive hd hβ hn (Eventually.of_forall hr'))
  rw [add_sub_cancel_right,show (-4)*((‖b‖^2-⟪(1:ℍ),b⟫_ℝ^2)/(2*D)) =
      -(2/D)*(‖b‖^2-⟪(1:ℍ),b⟫_ℝ^2) by ring] at hv
  refine hv.congr' ?_
  filter_upwards [hm'.eventually (lt_mem_nhds hp)] with j hj
  rw [he j]
  exact (log_motion hj (hs j) (B j) (T j)).symm

/-- Move a final readout into its center without any change of
normalization. In this frame the velocity subtracts the readout
generator on the left. -/
lemma move_readout (s : ℝ) (M : ℍ) (v : SU2) :
    rho s M v = rho s (quaternion v⁻¹ * M) 1 := by
  simpa only [frame_apply,inv_one,quaternion_one,mul_one,inv_mul_cancel] using
    (rho_frame s v⁻¹ 1 v M).symm

lemma pairing_real (M : ℍ) : pairing 1 M = M.re := by
  simp [pairing,quaternion_one,Quaternion.inner_def]

/-- At real limiting mean D the second penalty sees only the
component perpendicular to the real axis. -/
def transverseCost (D : ℝ) (B : ℍ) :=
  (2/D)*(‖B‖^2 - ⟪(1:ℍ),B⟫_ℝ^2)

def motionError (β u : ℝ) (M N B : ℍ) :=
  |log (rho (4*β) N 1) - log (rho (4*β) M 1) + 4/u*softSlope M B +
    transverseCost M.re B|

/-- Uniform in the link, the volume and the background as soon as the
affected mean is close to the given positive real interval.
The normalization cost is included for each displaced center. -/
theorem uniform_motion (K : ℝ) {ρ : ℝ} (hρ : 0 < ρ) {u β δ : ℕ → ℝ}
    (hu : Tendsto u atTop (𝓝 0)) (hβ : Tendsto β atTop atTop)
    (hs : ∀ j, β j * (u j)^2 = 1) (hδ : Tendsto δ atTop (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ j in atTop, ∀ M N B T : ℍ, N = M + u j • (B + u j • T) →
      ‖M‖ ≤ 1 → ‖N‖ ≤ 1 → ρ ≤ M.re → ‖M - M.re • (1:ℍ)‖ ≤ δ j →
      ‖B‖ ≤ K → ‖T‖ ≤ K → motionError (β j) (u j) M N B ≤ ε := by
  by_contra hf
  rw [not_eventually] at hf
  obtain ⟨j,hj,h⟩ := exists_seq_forall_of_frequently hf
  push Not at h
  choose M N B T hN hM hR hD hI hB hT he using h
  let c (r : ℝ) := Metric.closedBall (0:ℍ) r
  have hh : IsCompact (c 1 ×ˢ c K ×ˢ c K) :=
    (isCompact_closedBall _ _).prod ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _))
  have hc (i : ℕ) : (M i,B i,T i) ∈ c 1 ×ˢ c K ×ˢ c K := by
    simpa only [c,Set.mem_prod,Metric.mem_closedBall,dist_zero_right] using
      And.intro (hM i) (And.intro (hB i) (hT i))
  obtain ⟨⟨m,b,t⟩,_,φ,hφ,ha⟩ := hh.tendsto_subseq (x := fun i => (M i,B i,T i)) hc
  have hφ' := hφ.tendsto_atTop
  have hm : Tendsto (M ∘ φ) atTop (𝓝 m) := (continuous_fst.tendsto _).comp ha
  have hb : Tendsto (B ∘ φ) atTop (𝓝 b) := ((continuous_fst.comp continuous_snd).tendsto _).comp ha
  have ht : Tendsto (T ∘ φ) atTop (𝓝 t) := ((continuous_snd.comp continuous_snd).tendsto _).comp ha
  have hr : Tendsto (fun i => (M (φ i)).re) atTop (𝓝 m.re) :=
    (Quaternion.continuous_re.tendsto m).comp hm
  have hd : 0 < m.re := lt_of_lt_of_le hρ
    (ge_of_tendsto hr (Eventually.of_forall fun i => hD (φ i)))
  have hm' : m = m.re • (1:ℍ) := by
    apply sub_eq_zero.mp
    apply norm_eq_zero.mp
    exact tendsto_nhds_unique (hm.sub (hr.smul_const (1:ℍ))).norm
      (squeeze_zero (fun _ => norm_nonneg _) (fun i => hI (φ i)) ((hδ.comp hj).comp hφ'))
  have hh' := log_motion_limit (u := u ∘ j ∘ φ) (β := β ∘ j ∘ φ) (N := N ∘ φ) hd
    ((hu.comp hj).comp hφ') ((hβ.comp hj).comp hφ') (fun i => hs _)
    (hm.trans_eq (congrArg _ hm')) hb ht (fun i => hN _) (fun i => hM _) (fun i => hR _)
  have hc' := ((tendsto_const_nhds (x := (2:ℝ))).div hr
    (by linarith : m.re ≠ 0)).mul
    ((hb.norm.pow 2).sub (((tendsto_const_nhds (x := (1:ℍ))).inner (𝕜 := ℝ) hb).pow 2))
  have he' := (hh'.add hc').abs
  rw [neg_mul,neg_add_cancel,abs_zero] at he'
  obtain ⟨i,hi⟩ := (he'.eventually (gt_mem_nhds hε)).exists
  exact (he (φ i)).not_ge hi.le


/-- Velocity in the quaternion coordinates, before taking imaginary
parts. The final inverse readout is included as a left factor. -/
def velocity {X : Type*} (p : ℝ → X → ℍ) (x : X) :=
  deriv (fun u => p u x) 0

/-- A common global bound for the speed and the quadratic error
of finite rotated words and their normalized averages. -/
structure Motion {X : Type*} [TopologicalSpace X] (p : ℝ → X → ℍ) (L : ℝ) : Prop where
  nonneg : 0 ≤ L
  norm : ∀ u x, ‖p u x‖ ≤ 1
  continuous : ∀ u, Continuous (p u)
  regular : Continuous (velocity p)
  tangent : ∀ x, HasDerivAt (fun u => p u x) (velocity p x) 0
  speed : ∀ x, ‖velocity p x‖ ≤ L
  chord : ∀ u x, ‖p u x - p 0 x‖ ≤ |u| * L
  error : ∀ u x, ‖p u x - p 0 x - u • velocity p x‖ ≤ u^2 * L^2

namespace Motion

variable {X : Type*} [TopologicalSpace X] {p q : ℝ → X → ℍ} {L K : ℝ}

theorem mono (hp : Motion p L) (h : L ≤ K) : Motion p K where
  nonneg := hp.nonneg.trans h
  norm := hp.norm
  continuous := hp.continuous
  regular := hp.regular
  tangent := hp.tangent
  speed := fun x => (hp.speed x).trans h
  chord := fun u x => (hp.chord u x).trans (mul_le_mul_of_nonneg_left h (abs_nonneg _))
  error := fun u x => (hp.error u x).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hp.nonneg h 2) (sq_nonneg _))

theorem fixed {f : X → ℍ} (hf : Continuous f) (hn : ∀ x, ‖f x‖ ≤ 1) :
    Motion (fun _ => f) 0 := by
  have he : velocity (fun _ => f) = fun _ => 0 := funext fun x => deriv_const _ _
  refine ⟨le_rfl,fun _ => hn,fun _ => hf,?_,?_,?_,?_,?_⟩
  · rw [he]; exact continuous_const
  · intro x; rw [he]; exact hasDerivAt_const _ _
  · simp [he]
  · simp
  · simp [he]

lemma velocity_mul (hp : Motion p L) (hq : Motion q K) :
    velocity (fun u x => p u x * q u x) =
      fun x => velocity p x * q 0 x + p 0 x * velocity q x :=
  funext fun x => ((hp.tangent x).mul (hq.tangent x)).deriv

theorem mul (hp : Motion p L) (hq : Motion q K) :
    Motion (fun u x => p u x * q u x) (L+K) := by
  have hL := hp.nonneg
  have hK := hq.nonneg
  refine ⟨add_nonneg hL hK,?_,fun u => (hp.continuous u).mul (hq.continuous u),?_,?_,?_,?_,?_⟩
  · intro u x
    rw [norm_mul]
    exact mul_le_one₀ (hp.norm u x) (norm_nonneg _) (hq.norm u x)
  · rw [hp.velocity_mul hq]
    exact (hp.regular.mul (hq.continuous _)).add ((hp.continuous _).mul hq.regular)
  · intro x; rw [hp.velocity_mul hq]; exact (hp.tangent x).mul (hq.tangent x)
  · intro x
    rw [hp.velocity_mul hq]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul,norm_mul]
    exact add_le_add
      ((mul_le_of_le_one_right (norm_nonneg _) (hq.norm _ _)).trans (hp.speed x))
      ((mul_le_of_le_one_left (norm_nonneg _) (hp.norm _ _)).trans (hq.speed x))
  · intro u x
    rw [show p u x*q u x-p 0 x*q 0 x =
      (p u x-p 0 x)*q u x+p 0 x*(q u x-q 0 x) by noncomm_ring,mul_add]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul,norm_mul]
    exact add_le_add
      ((mul_le_of_le_one_right (norm_nonneg _) (hq.norm _ _)).trans (hp.chord u x))
      ((mul_le_of_le_one_left (norm_nonneg _) (hp.norm _ _)).trans (hq.chord u x))
  · intro u x
    rw [hp.velocity_mul hq,show p u x * q u x - p 0 x * q 0 x -
        u • (velocity p x * q 0 x + p 0 x * velocity q x) =
        (p u x-p 0 x-u • velocity p x)*q 0 x +
        p 0 x*(q u x-q 0 x-u • velocity q x) + (p u x-p 0 x)*(q u x-q 0 x) by
          rw [smul_add,← smul_mul_assoc,← mul_smul_comm]
          noncomm_ring]
    refine (norm_add_le _ _).trans ((add_le_add (norm_add_le _ _) le_rfl).trans ?_)
    rw [norm_mul,norm_mul,norm_mul]
    refine (add_le_add (add_le_add
      ((mul_le_of_le_one_right (norm_nonneg _) (hq.norm _ _)).trans (hp.error u x))
      ((mul_le_of_le_one_left (norm_nonneg _) (hp.norm _ _)).trans (hq.error u x)))
      (mul_le_mul (hp.chord u x) (hq.chord u x) (norm_nonneg _) (by positivity))).trans ?_
    rw [show |u| * L * (|u| * K) = u^2*L*K by rw [← sq_abs u];ring]
    linarith only [show 0 ≤ u^2*L*K by positivity]


theorem conjugate (hp : Motion p L) : Motion (fun u x => star (p u x)) L := by
  have he : velocity (fun u x => star (p u x)) = fun x => star (velocity p x) :=
    funext fun x => (hp.tangent x).star.deriv
  refine ⟨hp.nonneg,?_,fun u => (hp.continuous _).star,?_,?_,?_,?_,?_⟩
  · intro u x; rw [norm_star]; exact hp.norm u x
  · rw [he]; exact hp.regular.star
  · intro x; rw [he]; exact (hp.tangent x).star
  · intro x; rw [he,norm_star]; exact hp.speed x
  · intro u x; rw [← star_sub,norm_star]; exact hp.chord u x
  · intro u x
    have hh := hp.error u x
    rw [← norm_star,star_sub,star_sub,star_smul,star_trivial u] at hh
    rw [he]
    exact hh

open MaxwellAveragedBlock (Cell)

private lemma norm_average (f : Cell 4 → ℍ) (R : ℝ) (h : ∀ i, ‖f i‖ ≤ R) :
    ‖(1/16:ℝ) • ∑ i, f i‖ ≤ R := by
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ)<1/16)]
  refine (mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans
    (sum_le_sum (fun i _ => h i))) (by norm_num : (0:ℝ) ≤ 1/16)).trans_eq ?_
  simp [Cell]

theorem average {f : Cell 4 → ℝ → X → ℍ} (hp : ∀ i, Motion (f i) L) :
    Motion (fun u x => (1/16:ℝ) • ∑ i, f i u x) L := by
  have hh (x : X) :
      HasDerivAt (fun u => (1/16:ℝ) • ∑ i, f i u x)
        ((1/16:ℝ) • ∑ i, velocity (f i) x) 0 :=
    (HasDerivAt.fun_sum (u := (univ : Finset (Cell 4))) (fun i _ => (hp i).tangent x)).const_smul (1/16:ℝ)
  have he : velocity (fun u x => (1/16:ℝ) • ∑ i, f i u x) =
      fun x => (1/16:ℝ) • ∑ i, velocity (f i) x := funext fun x => (hh x).deriv
  refine ⟨(hp (fun _ => 0)).nonneg,?_,?_,?_,?_,?_,?_,?_⟩
  · exact fun u x => norm_average _ _ fun i => (hp i).norm u x
  · exact fun u => (continuous_const (y := (1/16:ℝ))).smul (continuous_finsetSum univ (fun i _ => (hp i).continuous u))
  · rw [he]; exact (continuous_const (y := (1/16:ℝ))).smul (continuous_finsetSum univ (fun i _ => (hp i).regular))
  · intro x; rw [he]; exact hh x
  · intro x; rw [he]; exact norm_average _ _ fun i => (hp i).speed x
  · intro u x
    rw [← smul_sub,← sum_sub_distrib]
    exact norm_average _ _ fun i => (hp i).chord u x
  · intro u x
    rw [he,smul_comm u,← smul_sub,← smul_sub,← sum_sub_distrib,Finset.smul_sum,← sum_sub_distrib]
    exact norm_average _ _ fun i => (hp i).error u x


private lemma sine_bound (t : ℝ) : |sin t - t| ≤ t^2/2 := by
  have hh (x : ℝ) (hx : 0 ≤ x) : |sin x - x| ≤ x^2/2 := by
    refine abs_le.mpr ⟨?_,(sub_nonpos.mpr (Real.sin_le hx)).trans (by positivity)⟩
    rcases le_total x 3 with h|h
    · linarith only [Real.sin_ge_sub_cube hx,
        mul_le_mul_of_nonneg_right h (sq_nonneg x)]
    · nlinarith only [Real.neg_one_le_sin x,h]
  rcases le_total 0 t with ht|ht
  · exact hh _ ht
  · have h := hh _ (neg_nonneg.mpr ht)
    rwa [sin_neg,neg_sub_neg,abs_sub_comm,neg_sq] at h

open WilsonKernelOutputResponse (flow_zero quaternion_flow generator_re)

theorem spin (a : Frame) (v : ℝ) :
    Motion (X := X) (fun u _ => quaternion (flow a (u*v))) |v| := by
  have hd : HasDerivAt (fun u : ℝ => quaternion (flow a (u*v))) (v • generator a) 0 := by
    have hh := (WilsonOrderedLie.hasDerivAt_quaternion_flow a 1)
    simp only [mul_one,quaternion_one] at hh
    have hg : HasDerivAt (fun u : ℝ => u*v) v 0 := by
      simpa using (hasDerivAt_id' (0:ℝ)).mul_const v
    exact hh.scomp_of_eq 0 hg (zero_mul v).symm
  have he : velocity (fun u (_ : X) => quaternion (flow a (u*v))) = fun _ => v • generator a :=
    funext fun _ => hd.deriv
  refine ⟨abs_nonneg _,fun u _ => (norm_quaternion _).le,fun _ => continuous_const,?_,?_,?_,?_,?_⟩
  · rw [he]; exact continuous_const
  · intro x; rw [he]; exact hd
  · intro x; rw [he]; simp [norm_smul,generator]
  · intro u x
    rw [zero_mul,flow_zero,quaternion_one,←abs_mul]
    apply le_of_sq_le_sq _ (abs_nonneg _)
    rw [norm_sub_sq_real,norm_quaternion,norm_one,sq_abs,Quaternion.inner_def,star_one,
      mul_one,quaternion_flow,Quaternion.re_add,Quaternion.re_smul,Quaternion.re_smul,
      generator_re,Quaternion.re_one,smul_eq_mul,smul_eq_mul]
    linarith only [Real.one_sub_sq_div_two_le_cos (x := u*v)]
  · intro u x
    rw [he,zero_mul,flow_zero,quaternion_one,quaternion_flow,smul_smul]
    have hx : |cos (u*v) - 1| ≤ (u*v)^2/2 :=
      abs_le.mpr ⟨by linarith only [Real.one_sub_sq_div_two_le_cos (x := u*v)],
        (sub_nonpos.mpr (cos_le_one _)).trans (by positivity)⟩
    have hh := norm_add_le ((cos (u*v)-1) • (1:ℍ)) ((sin (u*v)-u*v) • generator a)
    simp only [norm_smul,norm_one,generator,norm_quaternion,Real.norm_eq_abs,mul_one] at hh
    rw [show cos (u*v) • (1:ℍ)+sin (u*v) • generator a - 1 - (u*v) • generator a =
      (cos (u*v)-1) • (1:ℍ) + (sin (u*v)-u*v) • generator a by
      rw [sub_smul,sub_smul,one_smul]; abel]
    refine hh.trans ((add_le_add hx (sine_bound _)).trans_eq ?_)
    rw [sq_abs]
    ring


open SU2WilsonAveragedPaths (walk path directions connector)
open MaxwellAveragedBlock (cellPoint)

/-- The same error budget applies to all words of a given length. -/
theorem ordered {A : ℝ → X → Field n}
    (h : ∀ i, Motion (fun t x => quaternion (A t x i)) L)
    (s : Site 4 n) (ds : List (Fin 4)) :
    Motion (fun t x => quaternion (walk (A t x) s ds)) (ds.length*L) := by
  induction ds generalizing s with
  | nil =>
    simp only [walk,quaternion_one,List.length_nil,Nat.cast_zero,zero_mul]
    exact fixed continuous_const (fun _ => (norm_one (α := ℍ)).le)
  | cons i ds ih =>
    simp only [walk,quaternion_mul,List.length_cons,Nat.cast_add_one]
    rw [add_mul,one_mul,add_comm _ L]
    exact (h (s,i)).mul (ih (s + step i))

theorem routes {A : ℝ → X → Field (doubleIndex n)} (hL : 0 ≤ L)
    (h : ∀ i, Motion (fun t x => quaternion (A t x i)) L)
    (l : Link 4 n) (ε : Cell 4) :
    Motion (fun t x => quaternion (path (A t x) l ε)) (10*L) := by
  have hc (s : Site 4 n) : Motion (fun t x => quaternion (connector (A t x) s ε)) (4*L) :=
    (ordered h (doubleSite s) (directions ε)).mono
      (mul_le_mul_of_nonneg_right (by exact_mod_cast SU2WilsonAveragedStability.directions_length ε) hL)
  simp only [path,quaternion_mul,SU2WilsonAveragedLinearization.quaternion_inv_star]
  exact ((((hc l.1).mul (h (cellPoint l.1 ε,l.2))).mul
    (h (cellPoint l.1 ε+step l.2,l.2))).mul (hc (l.1+step l.2)).conjugate).mono (by linarith)

theorem centers {A : ℝ → X → Field (doubleIndex n)} (hL : 0 ≤ L)
    (h : ∀ i, Motion (fun t x => quaternion (A t x i)) L) (l : Link 4 n) :
    Motion (fun t x => mean (A t x) l) (10*L) :=
  average (fun ε => routes hL h l ε)

end Motion

/-- Left rotation of each link in its own frame. Zero amplitudes
keep the corresponding links fixed. -/
def shifts (c : Link 4 n → Frame) (b : Link 4 n → ℝ) (u : ℝ) : Field n :=
  fun l => flow (c l) (u*b l)

@[simp] lemma shifts_zero (c : Link 4 n → Frame) (b : Link 4 n → ℝ) : shifts c b 0 = 1 :=
  funext fun l => by simp [shifts]

theorem shifts_motion {K : ℝ} (c : Link 4 n → Frame) (b : Link 4 n → ℝ)
    (hb : ∀ i, |b i| ≤ K) (i : Link 4 n) :
    Motion (fun t (U : Field n) => quaternion ((shifts c b t * U) i)) K := by
  have h := Motion.fixed (f := fun U : Field n => quaternion (U i))
    (by fun_prop) (fun U => (norm_quaternion _).le)
  simp only [Pi.mul_apply,shifts,quaternion_mul]
  exact ((Motion.spin (c i) (b i)).mul h).mono (by simpa using hb i)


abbrev Middle (n : ℕ) := Link 4 (doubleIndex n)

def movingMean (c : Middle n → Frame) (b : Middle n → ℝ)
    (a : Frame) (v : Link 4 n → ℝ) (i : Link 4 n)
    (u : ℝ) (U : Field (doubleIndex n)) :=
  quaternion (flow a (u*v i))⁻¹ * mean (shifts c b u * U) i

lemma movingMean_zero (c : Middle n → Frame) (b : Middle n → ℝ)
    (a : Frame) (v : Link 4 n → ℝ) (i : Link 4 n) (U : Field (doubleIndex n)) :
    movingMean c b a v i 0 U = mean U i := by
  simp [movingMean,quaternion_one]

/-- At most ten factors in an implementing path and one for the
inverse readout. The velocity includes all repeated occurrences of
rotated links, preserving their order. -/
theorem movingMean_motion (c : Middle n → Frame) (b : Middle n → ℝ)
    (a : Frame) (v : Link 4 n → ℝ) (i : Link 4 n) {K : ℝ}
    (hK : 0 ≤ K) (hb : ∀ l, |b l| ≤ K) (hv : |v i| ≤ K) :
    Motion (movingMean c b a v i) (11*K) := by
  have hh := Motion.centers (A := fun t U => shifts c b t * U) hK (shifts_motion c b hb) i
  unfold movingMean
  simp only [SU2WilsonAveragedLinearization.quaternion_inv_star]
  exact ((Motion.spin a (v i)).conjugate.mul hh).mono (by linarith)


lemma Motion.displacement {X : Type*} [TopologicalSpace X] {p : ℝ → X → ℍ}
    {L : ℝ} (h : Motion p L) {u t : ℝ} (hu : u ≠ 0) (ht : |t| ≤ 1) (x : X) :
    ∃ B T : ℍ, B = t • velocity p x ∧ ‖B‖ ≤ L ∧ ‖T‖ ≤ L^2 ∧
      p (u*t) x = p 0 x + u • (B + u • T) := by
  let R := p (u*t) x - p 0 x - (u*t) • velocity p x
  refine ⟨_,(u^2)⁻¹ • R,rfl,?_,?_,?_⟩
  · rw [norm_smul,Real.norm_eq_abs]
    exact (mul_le_of_le_one_left (norm_nonneg _) ht).trans (h.speed x)
  · rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity),inv_mul_le_iff₀ (by positivity)]
    refine (h.error (u*t) x).trans ?_
    have ht' := pow_le_one₀ (abs_nonneg _) ht (n := 2)
    rw [sq_abs] at ht'
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (sq_nonneg _) ht') (sq_nonneg _)
  · rw [smul_add,smul_smul,smul_smul,← sq,smul_inv_smul₀ (by positivity : u^2 ≠ 0)]
    unfold R
    abel

lemma transverse_smul (D t : ℝ) (B : ℍ) :
    transverseCost D (t • B) = t^2 * transverseCost D B := by
  rw [transverseCost,transverseCost,norm_smul,Real.norm_eq_abs,real_inner_smul_right,
    mul_pow,mul_pow,sq_abs]
  ring

lemma softSlope_smul (M B : ℍ) (t : ℝ) :
    softSlope M (t • B) = t * softSlope M B := by
  rw [softSlope,softSlope,real_inner_smul_right,real_inner_smul_right]
  ring

/-- A uniform expansion for one complete moving path mean. The
rotation at readout is the same one used in the Wilson score test. -/
theorem movingMean_expansion {u β δ : ℕ → ℝ} {K ε ρ : ℝ} (hρ : 0 < ρ) (hK : 0 ≤ K) (hε : 0 < ε)
    (hu : Tendsto u atTop (𝓝 0)) (hβ : Tendsto β atTop atTop)
    (hs : ∀ j, β j * (u j)^2 = 1) (hδ : Tendsto δ atTop (𝓝 0)) :
    ∀ᶠ j in atTop, ∀ {n : ℕ} (c : Middle n → Frame) (b : Middle n → ℝ)
      (a : Frame) (v : Link 4 n → ℝ) (i : Link 4 n) (U : Field (doubleIndex n)) (t : ℝ),
      |t| ≤ 1 → (∀ l, |b l| ≤ K) → |v i| ≤ K →
      let M := mean U i
      let V := shifts c b (u j*t) * U
      let B := velocity (movingMean c b a v i) U
      ρ ≤ M.re → ‖M - M.re • (1:ℍ)‖ ≤ δ j →
      |log (rho (4*β j) (mean V i) (rotated v a (u j) t i)) -
        log (rho (4*β j) M 1) + t*(4/u j*softSlope M B) +
        t^2*transverseCost M.re B| ≤ ε := by
  filter_upwards [uniform_motion (max (11*K) ((11*K)^2)) hρ hu hβ hs hδ hε] with j hj
  intro n c b a v i U t ht hb hv M V B hr hd
  have hn : u j ≠ 0 := by intro h; have h' := hs j; simp [h] at h'
  have hm := movingMean_motion c b a v i hK hb hv
  obtain ⟨_,T,rfl,h1,h2,he⟩ := hm.displacement hn ht U
  rw [movingMean_zero] at he
  have h := hj M _ _ T he (norm_mean_le U i) (hm.norm _ _) hr hd
    (h1.trans (le_max_left _ _)) (h2.trans (le_max_right _ _))
  rw [motionError,softSlope_smul,transverse_smul,← mul_assoc, mul_comm (4/u j) t,
    mul_assoc] at h
  rw [move_readout,show rotated v a (u j) t i = flow a (u j*t*v i) by simp [rotated,mul_assoc]]
  exact h

/-- Middle field and fine history in that order. -/
abbrev History (n : ℕ) := Field (doubleIndex n) × Field (doubleIndex (doubleIndex n))

/-- The actual two-kernel integrand, retaining the initial Wilson
law and both radial normalizations. -/
def jointWeight (β z : ℝ) (H : C(Field (doubleIndex n),ℝ)) (V : Field n) :
    C(History n, ℝ) :=
  ⟨fun w => wilsonDensity (doubleIndex n) β w.2 *
    SU2WilsonAveragedBlock.density (doubleIndex n) (4*β) w *
    SU2WilsonAveragedBlock.density n (4*β) (V,w.1) * Real.exp (z*H w.1),by fun_prop⟩

lemma jointWeight_pos (β z : ℝ) (H : C(Field (doubleIndex n),ℝ))
    (V : Field n) (w : History n) : 0 < jointWeight β z H V w :=
  mul_pos (mul_pos (mul_pos (wilsonDensity_pos _ _ _) (SU2WilsonAveragedBlock.density_pos _ _ _))
    (SU2WilsonAveragedBlock.density_pos _ _ _)) (exp_pos _)

theorem joint_fubini (β z : ℝ) (H : C(Field (doubleIndex n),ℝ))
    (V : Field n) (U : Field (doubleIndex n)) :
    (∫ W, jointWeight β z H V (U,W)) = weight β z V H U := by
  change (∫ W, wilsonDensity (doubleIndex n) β W *
    SU2WilsonAveragedBlock.density (doubleIndex n) (4*β) (U,W) *
    SU2WilsonAveragedBlock.density n (4*β) (V,U) * Real.exp (z*H U)) =
    coupledDensity _ 4 β U * SU2WilsonAveragedBlock.density n (4*β) (V,U) *
    Real.exp ((1-(1-z))*H U)
  rw [integral_mul_const,integral_mul_const,sub_sub_cancel]
  rfl

theorem joint_event (β z : ℝ) (H : C(Field (doubleIndex n),ℝ))
    (V : Field n) (B : Set (Field (doubleIndex n))) :
    (∫ w in B ×ˢ Set.univ, jointWeight β z H V w) = ∫ U in B, weight β z V H U := by
  have hi := (jointWeight β z H V).continuous.integrable_of_hasCompactSupport
    (μ := volume.prod volume) (HasCompactSupport.of_compactSpace _)
  change (∫ w in B ×ˢ Set.univ, jointWeight β z H V w ∂volume.prod volume) = _
  rw [setIntegral_prod _ hi.integrableOn]
  simp only [Measure.restrict_univ,joint_fubini]

/-- Joint posterior on a middle-field event at identity readout.
A null conditioning event gives the zero measure. -/
def phase (β z : ℝ) (H : C(Field (doubleIndex n),ℝ)) (B : Set (Field (doubleIndex n))) :=
  normalizedLaw (volume.restrict (B ×ˢ Set.univ)) (jointWeight β z H 1)

instance phase_finite (β z : ℝ) (H : C(Field (doubleIndex n),ℝ)) (B : Set (Field (doubleIndex n))) :
    IsFiniteMeasure (phase β z H B) := by
  let μ : Measure (History n) := volume.restrict (B ×ˢ Set.univ)
  have hi : Integrable (jointWeight β z H 1) μ :=
    (jointWeight β z H 1).continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hp := jointWeight_pos β z H (1 : Field n)
  have hd : 0 ≤ ∫ w, jointWeight β z H (1 : Field n) w ∂μ := integral_nonneg fun w => (hp w).le
  apply isFiniteMeasure_withDensity
  rw [← ofReal_integral_eq_lintegral_ofReal (hi.div_const _)
    (Eventually.of_forall fun w => div_nonneg (hp w).le hd)]
  exact ENNReal.ofReal_ne_top


lemma phase_setIntegral (β z : ℝ) (H : C(Field (doubleIndex n),ℝ))
    (B : Set (Field (doubleIndex n))) {S : Set (History n)} (hs : MeasurableSet S)
    (F : History n → ℝ) :
    (∫ w in S, F w ∂phase β z H B) =
    (∫ w in S ∩ (B ×ˢ Set.univ), jointWeight β z H 1 w * F w) /
      (∫ U in B, weight β z 1 H U) := by
  have hp := jointWeight_pos β z H (1 : Field n)
  have hd : 0 ≤ ∫ U in B, weight β z 1 H U := integral_nonneg fun U => (weight_pos β z 1 H U).le
  rw [phase,normalizedLaw,setIntegral_withDensity_eq_setIntegral_toReal_smul (by fun_prop)
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top) _ hs,Measure.restrict_restrict hs]
  simp only [joint_event,ENNReal.toReal_ofReal (div_nonneg (hp _).le hd),
    smul_eq_mul,div_mul_eq_mul_div,integral_div]


def shiftedLog (β z : ℝ) (H : C(Field (doubleIndex n),ℝ)) (V : Field n)
    (L : Field (doubleIndex n)) (w : History n) :=
  log (jointWeight β z H V ((L,1)*w)) - log (jointWeight β z H 1 w)

lemma continuous_shiftedLog (β z : ℝ) (H : C(Field (doubleIndex n),ℝ))
    (V : Field n) (L : Field (doubleIndex n)) :
    Continuous (shiftedLog β z H V L) :=
  (((jointWeight β z H V).continuous.comp (continuous_const.mul continuous_id)).log
    (fun _ => (jointWeight_pos _ _ _ _ _).ne')).sub
      ((jointWeight β z H 1).continuous.log (fun _ => (jointWeight_pos _ _ _ _ _).ne'))

lemma shiftedLog_integral (β z : ℝ) (H : C(Field (doubleIndex n),ℝ))
    (B : Set (Field (doubleIndex n))) (V : Field n) (L : Field (doubleIndex n))
    {S : Set (History n)} (hs : MeasurableSet S) :
    (∫ w in S, Real.exp (shiftedLog β z H V L w) ∂phase β z H B) =
    (∫ w in S ∩ (B ×ˢ Set.univ), jointWeight β z H V ((L,1)*w)) /
      (∫ U in B, weight β z 1 H U) := by
  rw [phase_setIntegral _ _ _ _ hs]
  simp only [shiftedLog,exp_sub,exp_log (jointWeight_pos _ _ _ _ _),
    mul_div_cancel₀ _ (jointWeight_pos _ _ _ _ _).ne']

/-- Undo a middle-field change in the numerator on any observed
event. It suffices that the conditioning event is preserved. -/
theorem phase_change (β z : ℝ) (H : C(Field (doubleIndex n),ℝ))
    {B : Set (Field (doubleIndex n))} (hB : MeasurableSet B) (V : Field n)
    (L : Field (doubleIndex n)) (hl : ∀ U, L*U ∈ B ↔ U ∈ B)
    {S : Set (History n)} (hs : MeasurableSet S) :
    (∫ w in (fun w => (L,1)*w) ⁻¹' S, Real.exp (shiftedLog β z H V L w) ∂phase β z H B) =
      ∫ w in S, Real.exp (shiftedLog β z H V 1 w) ∂phase β z H B := by
  let f := jointWeight β z H V
  have hm : MeasurePreserving (fun w : History n => (L,1)*w) volume volume :=
    (measurePreserving_mul_left volume L).prod (measurePreserving_mul_left volume (1 : Field (doubleIndex (doubleIndex n))))
  have hS := hs.inter (hB.prod (MeasurableSet.univ (α := Field (doubleIndex (doubleIndex n)))))
  have hi := integral_map_of_stronglyMeasurable (μ := (volume : Measure (History n))) hm.measurable
    (f.continuous.stronglyMeasurable.indicator hS)
  rw [hm.map_eq] at hi
  rw [shiftedLog_integral _ _ _ _ _ _ (hs.preimage hm.measurable),
    shiftedLog_integral _ _ _ _ _ _ hs]
  change _ = (∫ w in S ∩ (B ×ˢ Set.univ), f (1*w)) / _
  simp only [one_mul]
  rw [← integral_indicator hS,hi,← integral_indicator
    ((hs.preimage hm.measurable).inter (hB.prod MeasurableSet.univ))]
  congr 1
  apply integral_congr_ae
  filter_upwards [] with w
  have h : (L,1)*w ∈ S ∩ (B ×ˢ Set.univ) ↔
      w ∈ ((fun w => (L,1)*w) ⁻¹' S) ∩ (B ×ˢ Set.univ) := by simp [Set.mem_prod,hl]
  by_cases hw : (L,1)*w ∈ S ∩ (B ×ˢ Set.univ)
  · rw [Set.indicator_of_mem hw,Set.indicator_of_mem (h.mp hw)]
  · rw [Set.indicator_of_notMem hw,Set.indicator_of_notMem (mt h.mpr hw)]


lemma joint_log (β z : ℝ) (H : C(Field (doubleIndex n),ℝ)) (V : Field n) (w : History n) :
    log (jointWeight β z H V w) =
    log (wilsonDensity (doubleIndex n) β w.2) +
      log (SU2WilsonAveragedBlock.density (doubleIndex n) (4*β) w) +
      log (SU2WilsonAveragedBlock.density n (4*β) (V,w.1)) + z*H w.1 := by
  have hp := wilsonDensity_pos (doubleIndex n) β w.2
  have h₁ := SU2WilsonAveragedBlock.density_pos (doubleIndex n) (4*β) w
  have h₂ := SU2WilsonAveragedBlock.density_pos n (4*β) (V,w.1)
  simp only [jointWeight,ContinuousMap.coe_mk,Real.log_mul (mul_pos (mul_pos hp h₁) h₂).ne'
    (Real.exp_pos _).ne',Real.log_exp,Real.log_mul (mul_pos hp h₁).ne' h₂.ne',
    Real.log_mul hp.ne' h₁.ne']

lemma shiftedLog_one (β z : ℝ) (H : C(Field (doubleIndex n),ℝ)) (V : Field n) (w : History n) :
    shiftedLog β z H V 1 w = logRatio β z H V w.1 := by
  change log (jointWeight β z H V (1*w)) - _ = _
  rw [one_mul,joint_log,joint_log,logRatio,log_weight,log_weight]
  ring

lemma phase_ratio (β z : ℝ) (H : C(Field (doubleIndex n),ℝ))
    (B : Set (Field (doubleIndex n))) (V : Field n) :
    (∫ w, Real.exp (shiftedLog β z H V 1 w) ∂phase β z H B) = ratio β z H B V := by
  have h := shiftedLog_integral β z H B V 1 MeasurableSet.univ
  change (∫ w in Set.univ, Real.exp (shiftedLog β z H V 1 w) ∂phase β z H B) =
    (∫ w in Set.univ ∩ (B ×ˢ Set.univ), jointWeight β z H V (1*w)) / _ at h
  simpa only [one_mul,Measure.restrict_univ,Set.univ_inter,joint_event,ratio] using h


open _root_.ProbabilityTheory (cond)

/-- The middle marginal is exactly the conditioning used in the
single-readout test, including when the event is null. -/
theorem phase_real (β z : ℝ) (H : C(Field (doubleIndex n),ℝ))
    {B S : Set (Field (doubleIndex n))} (hB : MeasurableSet B) (hs : MeasurableSet S) :
    (phase β z H B).real (S ×ˢ Set.univ) =
      (cond (tilted β z 1 H) B).real S := by
  have he := phase_setIntegral β z H B (hs.prod MeasurableSet.univ) (fun _ => 1)
  simp only [Set.prod_inter_prod,Set.inter_self,integral_const,measureReal_restrict_apply MeasurableSet.univ,Set.univ_inter,
    smul_eq_mul,mul_one,joint_event] at he
  rw [he,Set.inter_comm,Measure.real,_root_.ProbabilityTheory.cond_apply hB,
    ENNReal.toReal_mul,ENNReal.toReal_inv]
  change _ = ((tilted β z 1 H).real B)⁻¹ * (tilted β z 1 H).real (B ∩ S)
  rw [tilted_real _ _ _ _ hB,tilted_real _ _ _ _ (hB.inter hs),mul_comm,←div_eq_mul_inv,
    div_div_div_cancel_right₀ (WilsonBlockElimination.partition_pos volume _ (weight_pos β z 1 H)).ne']

open StrongCouplingCrossing (linkAt)
open SU2WilsonAssembly.ScaleTwo (plaquetteAction plaquetteAction_apply)
open WilsonCollectiveResponse.LocalRetention (value)

/-- Only edges outside the marked plaquettes may move. -/
def Unmarked (A : Finset (Face n)) (b : Middle n → ℝ) : Prop :=
  ∀ p ∈ A, ∀ i, b (linkAt p i) = 0

lemma Unmarked.fixed {A : Finset (Face n)} {b : Middle n → ℝ} (h : Unmarked A b)
    (c : Middle n → Frame) (t : ℝ) (U : Field (doubleIndex n)) :
    ∀ p ∈ A, plaquetteAction p (shifts c b t * U) = plaquetteAction p U := by
  intro p hp
  simp only [plaquetteAction_apply, Pi.mul_apply,shifts,h p hp,mul_zero,
    WilsonKernelOutputResponse.flow_zero,one_mul]

lemma Unmarked.event {A : Finset (Face n)} {b : Middle n → ℝ} (h : Unmarked A b)
    (c : Middle n → Frame) (t : ℝ) (U : Field (doubleIndex n)) :
    shifts c b t * U ∈ activated A ↔ U ∈ activated A := by
  constructor
  · rintro ⟨p,hp,he⟩
    exact ⟨p,hp,by rwa [h.fixed c t U p hp] at he⟩
  · rintro ⟨p,hp,he⟩
    exact ⟨p,hp,by rwa [h.fixed c t U p hp]⟩

lemma Unmarked.score {A : Finset (Face n)} {b : Middle n → ℝ} (h : Unmarked A b)
    (β : ℝ) (P : Face n → C(ℝ,ℝ)) (c : Middle n → Frame) (t : ℝ)
    (U : Field (doubleIndex n)) :
    scores β P A (shifts c b t * U) = scores β P A U := by
  simp only [scores,value,ContinuousMap.coe_mk]
  exact sum_congr rfl fun p hp => by rw [h.fixed c t U p hp]


open SU2WilsonAveragedFiniteEnergy (log_density_eq_sum)

/-- Signed alignment at the first kernel. In particular a center of
zero norm makes no contribution, without any division by that norm. -/
def alignment (b : Middle n → ℝ) (w : History n) :=
  ∑ e, 2 * b e ^ 2 * pairing (w.1 e) (mean w.2 e)

def initialCurrent (c : Middle n → Frame) (b : Middle n → ℝ) (g : ℝ) (w : History n) :=
  ∑ e, 4 / g * b e * tangentPair (c e) (frame 1 (w.1 e) (mean w.2 e)) 1

lemma initial_error (c : Middle n → Frame) (b : Middle n → ℝ) (w : History n)
    {g t β : ℝ} (hb : β*g^2=1) (hg : |g| ≤ 1) (ht : |t| ≤ 1) :
    |-t^2*alignment b w + t*initialCurrent c b g w -
      (log (SU2WilsonAveragedBlock.density (doubleIndex n) (4*β) (shifts c b (g*t) * w.1,w.2)) -
       log (SU2WilsonAveragedBlock.density (doubleIndex n) (4*β) (w.1,w.2)))| ≤
      |g| * rotationBound b := by
  unfold alignment initialCurrent rotationBound
  rw [log_density_eq_sum,log_density_eq_sum,← sum_sub_distrib,
    mul_sum,mul_sum,← sum_add_distrib,← sum_sub_distrib,mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (sum_le_sum fun e _ => ?_)
  let v := w.1 e
  let q := mean w.2 e
  have he : pairing 1 (frame 1 v q) = pairing v q := by
    simpa only [one_mul,mul_inv_cancel] using pairing_frame 1 v v q
  have he' (u : SU2) : rho (4*β) (frame 1 v q) u = rho (4*β) q (u*v) := by
    simpa only [one_mul,mul_inv_cancel_right] using rho_frame (4*β) 1 v (u*v) q
  have hp : ‖frame 1 v q‖ ≤ 1 := by rw [LinearIsometryEquiv.norm_map]; exact norm_mean_le _ _
  have hx := rotation_local (c e) hp (b e) hb hg ht
  rw [he,he',he',one_mul] at hx
  simp only [Pi.mul_apply,shifts,mul_assoc g]
  exact hx


/-- Simultaneous rotations of the middle links and final readout.
The output stencil must contain every center that changes, including
any repeated occurrence of a middle edge in the ordered paths. -/
structure Variation (n : ℕ) where
  c : Middle n → Frame
  b : Middle n → ℝ
  a : Frame
  v : Link 4 n → ℝ
  S : Finset (Link 4 n)
  outside : ∀ i ∉ S, v i = 0 ∧
    ∀ (u : ℝ) (U : Field (doubleIndex n)), mean (shifts c b u * U) i = mean U i

namespace Variation

variable (d : Variation n)

structure Bounded (K : ℝ) : Prop where
  initial : rotationBound d.b ≤ K
  final : rotationBound d.v ≤ K
  size : (d.S.card : ℝ) ≤ K

def regular (r δ : ℝ) (U : Field (doubleIndex n)) : Prop :=
  ∀ i ∈ d.S, r ≤ (mean U i).re ∧
    ‖mean U i - (mean U i).re • (1:ℍ)‖ ≤ δ

def region (r δ : ℝ) : Set (History n) := {w | d.regular r δ w.1}

def jet (i : Link 4 n) := velocity (movingMean d.c d.b d.a d.v i)

/-- The coefficient of the negative squared amplitude. Only the
region with strictly positive real part is used for this expansion. -/
def quadratic (w : History n) :=
  alignment d.b w +
    ∑ i ∈ d.S, transverseCost (mean w.1 i).re (d.jet i w.1)

def linear (g : ℝ) (w : History n) :=
  initialCurrent d.c d.b g w -
    ∑ i ∈ d.S, 4/g*softSlope (mean w.1 i) (d.jet i w.1)

lemma speed_of_cost (v : Link 4 n → ℝ) (i : Link 4 n) : |v i| ≤ rotationBound v + 1 := by
  have he (l) (_ : l ∈ (univ : Finset (Link 4 n))) :
      0 ≤ 2*v l^2 + |v l|^3 + |v l|^4 := by positivity
  have hi := single_le_sum he (mem_univ i)
  unfold rotationBound
  nlinarith only [hi,sq_nonneg (|v i|-1),sq_abs (v i),
    sq_nonneg (v i),show 0 ≤ |v i|^3 by positivity,show 0 ≤ |v i|^4 by positivity]

variable {d} {K : ℝ}

lemma Bounded.left (h : d.Bounded K) (e : Middle n) :
    |d.b e| ≤ K+1 := (speed_of_cost _ _).trans (by gcongr; exact h.initial)

lemma Bounded.right (h : d.Bounded K) (i : Link 4 n) :
    |d.v i| ≤ K+1 := (speed_of_cost _ _).trans (by gcongr; exact h.final)

lemma Bounded.nonneg (h : d.Bounded K) : 0 ≤ K :=
  (Nat.cast_nonneg _).trans h.size

lemma Bounded.jet_bound (h : d.Bounded K) (i : Link 4 n) :
    Continuous (d.jet i) ∧ ∀ U, ‖d.jet i U‖ ≤ 11*(K+1) := by
  have hm := movingMean_motion d.c d.b d.a d.v i
    (add_nonneg h.nonneg zero_le_one) h.left (h.right i)
  exact ⟨hm.regular,hm.speed⟩


lemma region_closed (d : Variation n) (r δ : ℝ) : IsClosed (d.region r δ) := by
  simp only [region,regular,Set.ofPred_forall]
  refine isClosed_iInter fun i => isClosed_iInter fun _ => ?_
  have h := (SU2WilsonAveragedPaths.continuous_mean i).comp
    (continuous_fst (Y := Field (doubleIndex (doubleIndex n))))
  have hr := Quaternion.continuous_re.comp h
  exact (isClosed_le continuous_const hr).inter
    (isClosed_le (h.sub (hr.smul continuous_const)).norm continuous_const)

lemma continuous_alignment (b : Middle n → ℝ) :
    Continuous (alignment b) := by
  unfold alignment pairing
  exact continuous_finsetSum _ fun e _ => continuous_const.mul
    ((show Continuous (fun w : History n => quaternion (w.1 e)) by fun_prop).inner
      ((SU2WilsonAveragedPaths.continuous_mean e).comp continuous_snd))

lemma continuous_initialCurrent (c : Middle n → Frame) (b : Middle n → ℝ) (g : ℝ) :
    Continuous (initialCurrent c b g) := by
  unfold initialCurrent tangentPair
  simp only [frame_apply]
  apply continuous_finsetSum
  intro e _
  have hm := (SU2WilsonAveragedPaths.continuous_mean e).comp
    (continuous_snd (X := Field (doubleIndex n)))
  have he := (continuous_apply e).comp
    (continuous_fst (X := Field (doubleIndex n)) (Y := Field (doubleIndex (doubleIndex n))))
  have hq := (hm.const_mul (quaternion 1)).mul (continuous_quaternion.comp he.inv)
  have hp := (continuous_const (y := generator (c e) * quaternion 1)).inner hq (𝕜 := ℝ)
  exact hp.const_mul (4 / g * b e)

lemma re_small (q : ℍ) : |q.re| ≤ ‖q‖ := by rw [← pairing_real]; exact abs_pairing_le _ _

lemma Bounded.quadratic_measurable (h : d.Bounded K) :
    Measurable d.quadratic := by
  apply (continuous_alignment _).measurable.add
  refine Finset.measurable_fun_sum _ fun i _ => ?_
  have hm := (SU2WilsonAveragedPaths.continuous_mean i).comp
    (continuous_fst (Y := Field (doubleIndex (doubleIndex n))))
  have hj := (h.jet_bound i).1.comp
    (continuous_fst (Y := Field (doubleIndex (doubleIndex n))))
  exact (measurable_const.div (Quaternion.continuous_re.comp hm).measurable).mul
    (((hj.norm.pow 2).sub ((continuous_const.inner hj).pow 2)).measurable)

lemma Bounded.coefficients (h : d.Bounded K) {ρ : ℝ} (hρ : 0 < ρ) (g δ : ℝ) :
    ContinuousOn d.quadratic (d.region (ρ/2) δ) ∧ ContinuousOn (d.linear g) (d.region (ρ/2) δ) := by
  have hr (i) (hi : i ∈ d.S) (w) (hw : w ∈ d.region (ρ/2) δ) :
      0 < (mean w.1 i).re := lt_of_lt_of_le (half_pos hρ) (hw i hi).1
  have hm (i : Link 4 n) := (SU2WilsonAveragedPaths.continuous_mean i).comp
    (continuous_fst (Y := Field (doubleIndex (doubleIndex n))))
  have hj (i : Link 4 n) := (h.jet_bound i).1.comp
    (continuous_fst (Y := Field (doubleIndex (doubleIndex n))))
  constructor
  · refine (continuous_alignment _).continuousOn.add (continuousOn_finsetSum _ fun i hi => ?_)
    exact (continuousOn_const.div (Quaternion.continuous_re.comp (hm i)).continuousOn
      (fun w hw => (hr i hi w hw).ne')).mul
      (((hj i).norm.pow 2).sub ((continuous_const.inner (hj i)).pow 2)).continuousOn
  · refine (continuous_initialCurrent _ _ _).continuousOn.sub
      (continuousOn_finsetSum _ fun i hi => continuousOn_const.mul ?_)
    have hu (w) (hw : w ∈ d.region (ρ/2) δ) : 0 < ‖mean w.1 i‖ :=
      (hr i hi w hw).trans_le ((le_abs_self _).trans (re_small _))
    have hp := ((hm i).inner (hj i) (𝕜 := ℝ)).continuousOn.div (hm i).norm.continuousOn
      (fun w hw => (hu w hw).ne')
    have hq := (continuous_const (y := (1:ℍ))).inner (hj i) (𝕜 := ℝ)
    have hh := hp.sub hq.continuousOn
    exact hh


lemma alignment_le (b : Middle n → ℝ) (w : History n) :
    alignment b w ≤ rotationBound b := by
  refine sum_le_sum fun i _ => ?_
  have hi := (abs_le.mp ((abs_pairing_le (w.1 i) _).trans (norm_mean_le w.2 i))).2
  exact (mul_le_of_le_one_right (by positivity) hi).trans
    ((le_add_of_nonneg_right (by positivity)).trans (le_add_of_nonneg_right (by positivity)))

lemma Bounded.quadratic_le (h : d.Bounded K) {ρ : ℝ} (hρ : 0 < ρ) {δ : ℝ}
    (w) (hw : w ∈ d.region (ρ/2) δ) :
    d.quadratic w ≤ K + K*((2/(ρ/2))*(11*(K+1))^2) := by
  refine add_le_add ((alignment_le d.b w).trans h.initial) ?_
  refine (sum_le_sum (g := fun _ => (2/(ρ/2))*(11*(K+1))^2) fun i hi => ?_).trans ?_
  · have hd := (hw i hi).1
    have hu : 0 < (mean w.1 i).re := lt_of_lt_of_le (half_pos hρ) hd
    unfold transverseCost
    refine (mul_le_mul_of_nonneg_left (sub_le_self _ (sq_nonneg _))
      (show 0 ≤ 2/(mean w.1 i).re by positivity)).trans ?_
    exact mul_le_mul (div_le_div_of_nonneg_left (by norm_num) (half_pos hρ) hd)
      (pow_le_pow_left₀ (norm_nonneg _) ((h.jet_bound i).2 w.1) _) (by positivity) (by positivity)
  · rw [sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right h.size (by positivity)


lemma last_log (d : Variation n) (β g t : ℝ) (U : Field (doubleIndex n)) :
    log (SU2WilsonAveragedBlock.density n (4*β) (rotated d.v d.a g t,shifts d.c d.b (g*t)*U)) -
      log (SU2WilsonAveragedBlock.density n (4*β) (1,U)) =
    ∑ i ∈ d.S, (log (rho (4*β) (mean (shifts d.c d.b (g*t)*U) i) (rotated d.v d.a g t i)) -
      log (rho (4*β) (mean U i) 1)) := by
  rw [log_density_eq_sum,log_density_eq_sum,← sum_sub_distrib]
  simp only [Pi.one_apply]
  refine (sum_subset (subset_univ d.S) ?_).symm
  intro i _ hi
  simp [rotated,(d.outside i hi).1,(d.outside i hi).2]

theorem expansion {g β δ : ℕ → ℝ} {ε ρ : ℝ} (hρ : 0 < ρ) (hK : 0 ≤ K) (hε : 0 < ε)
    (hg : Tendsto g atTop (𝓝 0)) (hβ : Tendsto β atTop atTop)
    (hs : ∀ j, β j * (g j)^2 = 1) (hδ : Tendsto δ atTop (𝓝 0)) :
    ∀ᶠ j in atTop, ∀ {n : ℕ} (d : Variation n), d.Bounded K →
      ∀ (A : Finset (Face n)), Unmarked A d.b →
      ∀ (P : Face n → C(ℝ,ℝ)) (z t : ℝ), |t| ≤ 1 →
      ∀ w ∈ d.region (ρ/2) (δ j),
      |-t^2*d.quadratic w + t*d.linear (g j) w -
        shiftedLog (β j) z (scores (β j) P A) (rotated d.v d.a (g j) t)
          (shifts d.c d.b (g j*t)) w| ≤ ε := by
  let η := ε/(2*(K+1))
  have hη : 0 < η := by unfold η; positivity
  filter_upwards [movingMean_expansion (half_pos hρ) (add_nonneg hK zero_le_one) hη hg hβ hs hδ,
    hg.abs.eventually (gt_mem_nhds (by simpa using hη : |(0:ℝ)| < η)),
    hg.abs.eventually (gt_mem_nhds (by norm_num : |(0:ℝ)| < 1))] with j hj hh hu
  intro n d hd A ha P z t ht w hw
  let L := shifts d.c d.b (g j*t)
  let V := rotated d.v d.a (g j) t
  let Q := fun i => transverseCost (mean w.1 i).re (d.jet i w.1)
  let X := fun i => 4/g j*softSlope (mean w.1 i) (d.jet i w.1)
  let R := fun i => log (rho (4*β j) (mean (L*w.1) i) (V i)) - log (rho (4*β j) (mean w.1 i) 1)
  have he : |(∑ i ∈ d.S, R i) + t*(∑ i ∈ d.S, X i) + t^2*(∑ i ∈ d.S, Q i)| ≤ K*η := by
    rw [mul_sum,mul_sum,← sum_add_distrib,← sum_add_distrib]
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (g := fun _ => η) ?_).trans ?_)
    · exact fun i hi => hj d.c d.b d.a d.v i w.1 t ht hd.left (hd.right i) (hw i hi).1 (hw i hi).2
    · rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right hd.size hη.le
  let D := fun U => log (SU2WilsonAveragedBlock.density (doubleIndex n) (4*β j) (U,w.2))
  have hi : |-t^2*alignment d.b w + t*initialCurrent d.c d.b (g j) w -
      (D (L*w.1) - D w.1)| ≤ η*K :=
    (initial_error d.c d.b w (hs j) hu.le ht).trans (mul_le_mul hh.le hd.initial
      (sum_nonneg fun _ _ => by positivity) hη.le)
  have hsplit : shiftedLog (β j) z (scores (β j) P A) V L w =
      D (L*w.1) - D w.1 + (∑ i ∈ d.S, R i) := by
    rw [shiftedLog,joint_log,joint_log]
    rw [show (L, (1 : Field (doubleIndex (doubleIndex n))))*w = (L*w.1,w.2) by ext1 <;> simp]
    simp only [L,ha.score]
    unfold D R L V
    rw [← last_log]
    ring
  rw [hsplit]
  change |-t^2*(alignment d.b w + ∑ i ∈ d.S, Q i) + t*(initialCurrent d.c d.b (g j) w -
    ∑ i ∈ d.S, X i) - _| ≤ _
  have hb : η*K + K*η ≤ ε := by
    have hu' : η*(2*(K+1))=ε := div_mul_cancel₀ _ (by positivity)
    linarith only [hη,hu']
  exact abs_le.mpr ⟨by linarith only [(abs_le.mp hi).1,(abs_le.mp he).2,hb],
    by linarith only [(abs_le.mp hi).2,(abs_le.mp he).1,hb]⟩


lemma region_mono (d : Variation n) {ρ δ : ℝ} (hρ : 0 < ρ) (hd : 0 ≤ δ) :
    d.region ρ (δ/2) ⊆ d.region (ρ/2) δ := by
  intro w hw i hi
  exact ⟨le_trans (half_le_self hρ.le) (hw i hi).1,(hw i hi).2.trans (by linarith)⟩

lemma region_shift {g : ℕ → ℝ} {ρ : ℝ} (hρ : 0 < ρ) (hK : 0 ≤ K) (hg : Tendsto g atTop (𝓝 0)) :
    ∀ᶠ j in atTop, ∀ {n : ℕ} (d : Variation n), d.Bounded K →
      ∀ t : ℝ, |t| ≤ 1 → (d.region (ρ/2) (√|g j|))ᶜ ⊆
        (fun w : History n => (shifts d.c d.b (g j*t),1)*w) ⁻¹'
          (d.region ρ (√|g j|/2))ᶜ := by
  have he : Tendsto (fun j => √|g j| * (10*(K+1))) atTop (𝓝 0) := by
    simpa using hg.abs.sqrt.mul_const (10*(K+1))
  have hr : Tendsto (fun j => |g j| * (10*(K+1))) atTop (𝓝 0) := by
    simpa using hg.abs.mul_const (10*(K+1))
  filter_upwards [he.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/4)),
    hr.eventually (gt_mem_nhds (half_pos hρ))] with j hj hk
  intro n d hd t ht w hw he'
  apply hw
  intro i hi
  let M := mean w.1 i
  let N := mean (shifts d.c d.b (g j*t)*w.1) i
  have hn : ρ ≤ N.re ∧ ‖N-N.re • (1:ℍ)‖ ≤ √|g j|/2 := he' i hi
  have hc : ‖N-M‖ ≤ |g j| *(10*(K+1)) := by
    have hu := (Motion.centers (A := fun u U => shifts d.c d.b u * U) (add_nonneg hK zero_le_one)
      (shifts_motion d.c d.b hd.left) i).chord (g j*t) w.1
    simp only [shifts_zero,one_mul,abs_mul] at hu
    exact hu.trans (mul_le_mul_of_nonneg_right
      (mul_le_of_le_one_right (abs_nonneg _) ht) (by positivity))
  have hq : |N.re-M.re| ≤ ‖N-M‖ := re_small (N-M)
  constructor
  · change ρ/2 ≤ M.re
    linarith only [hn.1,(abs_le.mp hq).2,hc,hk]
  · have hm : ‖M-M.re • (1:ℍ)‖ ≤ ‖N-N.re • (1:ℍ)‖ + ‖N-M‖ + |N.re-M.re| := by
      conv_lhs => rw [show M-M.re • (1:ℍ) = N-N.re • 1 - (N-M) + (N.re-M.re) • 1 by
        rw [sub_smul]; abel]
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul,Real.norm_eq_abs,norm_one,mul_one]
      exact add_le_add_left (norm_sub_le _ _) _
    have hl := mul_le_mul_of_nonneg_left hj.le (Real.sqrt_nonneg |g j|)
    rw [← mul_assoc,← sq,Real.sq_sqrt (abs_nonneg _)] at hl
    change ‖M-M.re • (1:ℍ)‖ ≤ _
    linarith only [hl,hq,hn.2,hc,hm]


lemma Bounded.half_ratio (h : d.Bounded K) (z : ℝ)
    (H : C(Field (doubleIndex n),ℝ)) {β g t : ℝ}
    (hb : β*g^2=1) (hg : |g| ≤ 1) (ht : |t| ≤ 1) (w : History n) :
    2*shiftedLog β z H (rotated d.v d.a g (t/2)) 1 w ≤
      4*K + shiftedLog β z H (rotated d.v d.a g t) 1 w := by
  rw [shiftedLog_one,shiftedLog_one]
  have hu : |t/2| ≤ 1 := by rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]; linarith
  have hc : |g| * rotationBound d.v ≤ K :=
    (mul_le_of_le_one_left (sum_nonneg fun _ _ => by positivity) hg).trans h.final
  have h₁ := abs_le.mp ((rotation_error z H d.a d.v hb hg ht w.1).trans hc)
  have h₂ := abs_le.mp ((rotation_error z H d.a d.v hb hg hu w.1).trans hc)
  have h₃ : t^2 * stiffness d.v w.1 ≤ K :=
    (mul_le_mul_of_nonneg_left ((stiffness_le d.v w.1).trans h.final) (sq_nonneg _)).trans
      (mul_le_of_le_one_left h.nonneg (by simpa only [one_pow,sq_abs] using pow_le_pow_left₀ (abs_nonneg t) ht 2))
  linarith only [h₁.2,h₂.1,h₃,h.nonneg]


private lemma choose_bound {W : ℕ → Type*} (B : ∀ j, Set (W j)) (err : ∀ j, W j → ℝ)
    (hu : ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop, ∀ w ∈ B j, err j w ≤ ε) :
    ∃ c : ℕ → ℝ, Tendsto c atTop (𝓝 0) ∧ ∀ᶠ j in atTop, ∀ w ∈ B j, err j w ≤ c j := by
  let S (j : ℕ) := insert (0:ℝ) (err j '' B j)
  have he (ε : ℝ) (hε : 0 < ε) : ∀ᶠ j in atTop, ∀ x ∈ S j, x ≤ ε := by
    filter_upwards [hu ε hε] with j hj
    rintro x (rfl|⟨w,hw,rfl⟩)
    · exact hε.le
    · exact hj w hw
  have hn (j) : (0:ℝ) ∈ S j := Set.mem_insert _ _
  have hb : ∀ᶠ j in atTop, BddAbove (S j) := by
    filter_upwards [he 1 one_pos] with j hj
    exact ⟨1,fun x hx => hj x hx⟩
  refine ⟨fun j => sSup (S j),tendsto_order.mpr ⟨?_,?_⟩,?_⟩
  · intro a ha
    filter_upwards [hb] with j hj
    exact ha.trans_le (le_csSup hj (hn j))
  · intro a ha
    filter_upwards [he (a/2) (by linarith)] with j hj
    exact (csSup_le ⟨0,hn j⟩ hj).trans_lt (by linarith)
  · filter_upwards [hb] with j hj w hw
    exact le_csSup hj (Set.mem_insert_of_mem _ (Set.mem_image_of_mem _ hw))


/-- Unmarked-link test under the actual tilted conditional law. The
inputs are a high-probability neighborhood of the positive real means
and a Gaussian limit for the readout partition ratio on the activated
event. No Gaussian approximation of the history itself is assumed.
The conclusion controls the signed first alignment together with the
transverse cost, even though the current may have no uniform bound. -/
theorem stiffness_test {κ γ ρ : ℝ} (hρ : 0 < ρ) (hk : γ < κ) (n : ℕ → ℕ)
    (A : ∀ j, Finset (Face (n j))) (P : ∀ j, Face (n j) → C(ℝ,ℝ))
    (d : ∀ j, Variation (n j)) (hd : ∀ j, (d j).Bounded K) (ha : ∀ j, Unmarked (A j) (d j).b)
    (β g z : ℕ → ℝ) (hg : Tendsto g atTop (𝓝 0)) (hβ : Tendsto β atTop atTop)
    (hs : ∀ j, β j * (g j)^2 = 1) :
    let H j := scores (β j) (P j) (A j)
    let μ j := phase (β j) (z j) (H j) (activated (A j))
    Tendsto (fun j => (μ j).real ((d j).region ρ (√|g j|/2))ᶜ) atTop (𝓝 0) →
    (∀ t ∈ Set.Icc (-1:ℝ) 1, Tendsto (fun j =>
      ratio (β j) (z j) (H j) (activated (A j)) (rotated (d j).v (d j).a (g j) t))
      atTop (𝓝 (Real.exp (-t^2*κ)))) →
    Tendsto (fun j => (μ j).real {w | (d j).quadratic w ≤ γ}) atTop (𝓝 0) := by
  intro H μ he hr
  let V (t : ℝ) (j : ℕ) := rotated (d j).v (d j).a (g j) t
  let L (t : ℝ) (j : ℕ) := shifts (d j).c (d j).b (g j*t)
  let B j := (d j).region (ρ/2) (√|g j|)
  let E j := ((d j).region ρ (√|g j|/2))ᶜ
  let f (t : ℝ) (j : ℕ) := shiftedLog (β j) (z j) (H j) (V t j) (L t j)
  let F (t : ℝ) (j : ℕ) := shiftedLog (β j) (z j) (H j) (V t j) 1
  have hh (t) (ht : t ∈ Set.Icc (-1:ℝ) 1) : |t/2| ≤ 1 :=
    abs_le.mpr ⟨by linarith only [ht.1],by linarith only [ht.2]⟩
  have hK := (hd 0).nonneg
  have hδ : Tendsto (fun j => √|g j|) atTop (𝓝 0) := by simpa using hg.abs.sqrt
  have hi (t : ℝ) (j : ℕ) : Integrable (fun w => Real.exp (f t j w)) (μ j) :=
    (continuous_shiftedLog _ _ _ _ _).rexp.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hc (t : ℝ) (j : ℕ) (S : Set (History (n j))) (hS : MeasurableSet S) :
      (∫ w in (fun w => (L t j,1)*w) ⁻¹' S, Real.exp (f t j w) ∂μ j) =
        ∫ w in S, Real.exp (F t j w) ∂μ j :=
    phase_change _ _ _ (activated_measurable _) _ _ ((ha j).event _ _) hS
  refine ProbabilityTheory.GeometricMomentRigidity.Symmetric.shifted_tail μ B (fun _ => E)
    (fun j => (d j).quadratic) (fun j => (d j).linear (g j)) f F
    (C := K+K*((2/(ρ/2))*(11*(K+1))^2)) (A := 4*K)
    hk (fun j => (region_closed _ _ _).measurableSet)
    (fun j => (hd j).quadratic_measurable) (fun j => (hd j).quadratic_le hρ)
    ?_ (fun _ _ => he) (fun t _ => hi t) ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · exact squeeze_zero (fun _ => measureReal_nonneg)
      (fun j => measureReal_mono (Set.compl_subset_compl.mpr
        ((d j).region_mono hρ (Real.sqrt_nonneg _)))) he
  · intro t _ j
    exact (continuous_shiftedLog _ _ _ _ _).rexp.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  · intro t _ j
    obtain ⟨h₁,h₂⟩ := (hd j).coefficients hρ (g j) (√|g j|)
    exact ContinuousOn.integrableOn_compact (region_closed _ _ _).isCompact
      (((continuousOn_const.mul h₁).add (continuousOn_const.mul h₂)).rexp)
  · intro t ht
    filter_upwards [hg.abs.eventually (gt_mem_nhds (by norm_num : |(0:ℝ)| < 1))] with j hj
    exact (hd j).half_ratio (z j) (H j) (hs j) hj.le (abs_le.mpr ht)
  · intro t _
    exact Eventually.of_forall fun j => by
      simpa only [Set.preimage_univ,Measure.restrict_univ] using
        hc (t/2) j Set.univ MeasurableSet.univ
  · intro t ht
    filter_upwards [region_shift hρ hK hg] with j hj
    rw [← hc (t/2) j (E j) (region_closed _ _ _).measurableSet.compl]
    apply setIntegral_mono_set (hi (t/2) j).integrableOn (Eventually.of_forall fun _ => exp_nonneg _)
    have sub := hj (d j) (hd j) (t/2) (hh t ht)
    filter_upwards [] with w
    exact @sub w
  · intro t ht
    apply choose_bound
    intro ε hε
    filter_upwards [expansion hρ hK hε hg hβ hs hδ] with j hj
    exact hj _ (hd j) _ (ha j) _ _ _ (hh t ht)
  · intro t ht
    exact (hr t ht).congr fun j => (phase_ratio _ _ _ _ _).symm

end Variation


namespace Endpoints

/-- A two-site redistribution is enough to get inside the region
with real mean at least 0.62 under the sharper kinetic hypothesis. -/
def siteTest (l : Link 4 n) (x : Site 4 n) :=
  if x = l.1 then -(9:ℝ)/100 else if x = l.1 + step l.2 then 9/100 else 0

def count (l : Link 4 n) (x : Site 4 n) :=
  (if x = l.1 then (1:ℝ) else 0) + if x = l.1 + step l.2 then 1 else 0

def incidence (l i : Link 4 n) := count l i.1 + count l (i.1 + step i.2)

lemma adjacent (x : Site 4 n) (i : Fin 4) : x + step i ≠ x := by
  have : Fact (1 < n+3) := ⟨by omega⟩
  intro h
  have hh := congrFun h i
  simp [step] at hh

lemma backward (x : Site 4 n) (i j : Fin 4) : x + step i + step j ≠ x := by
  have : Fact (1 < n+3) := ⟨by omega⟩
  intro h
  have hh := congrFun h i
  by_cases hi : i = j
  · have h₂ : (↑(2:ℕ) : ZMod (n+3)) = 0 := by
      have h' : (1:ZMod (n+3))+1=0 := by simpa [step,hi,add_assoc] using hh
      simpa only [one_add_one_eq_two,Nat.cast_ofNat] using h'
    exact (Nat.not_dvd_of_pos_of_lt (by decide : 0 < 2) (by omega : 2 < n+3))
      ((ZMod.natCast_eq_zero_iff _ _).mp h₂)
  · simp [step,hi] at hh

lemma unique_step (x : Site 4 n) {i j : Fin 4} (h : x + step i = x + step j) : i = j := by
  have : Fact (1 < n+3) := ⟨by omega⟩
  by_contra he
  have hh := congrFun h i
  simp [step,he] at hh

lemma counts (l : Link 4 n) : ∑ i, incidence l i = 16 := by
  have ht : ∑ x, count l x = 2 := by simp [count,sum_add_distrib]; norm_num
  have hs (i : Fin 4) : ∑ x, count l (x + step i) = 2 :=
    (Equiv.sum_comp (Equiv.addRight (step i)) (count l)).trans ht
  simp only [Fintype.sum_prod_type_right,incidence,sum_add_distrib,ht,hs]
  norm_num

lemma at_source (l : Link 4 n) :
    redistribute l (siteTest l) l = 41/50 ∧ incidence l l = 2 := by
  have he : (step l.2 : Site 4 n) ≠ 0 := by simpa using adjacent (0 : Site 4 n) l.2
  norm_num [redistribute,siteTest,incidence,count,he]

lemma off_source (l i : Link 4 n) (hi : i ≠ l) :
    (redistribute l (siteTest l) i)^2 = (9/100)^2 * incidence l i := by
  have ha := adjacent i.1 i.2
  have hb := adjacent l.1 l.2
  have hc := backward l.1 l.2 i.2
  have hd : i.1 = l.1 → i.1 + step i.2 ≠ l.1 + step l.2 :=
    fun hu hv => hi (Prod.ext hu (unique_step _ (hu ▸ hv)))
  unfold redistribute siteTest incidence count
  simp only [hi,↓reduceIte]
  split_ifs <;> first | norm_num1; done | solve_by_elim | grind


lemma off_square (l : Link 4 n) :
    ∑ i ∈ univ.erase l, (redistribute l (siteTest l) i)^2 = 14*(9/100)^2 := by
  have he := counts l
  rw [← add_sum_erase _ _ (mem_univ l),(at_source l).2] at he
  rw [sum_congr rfl (fun i hi => off_source l i (mem_erase.mp hi).1),← mul_sum]
  linarith only [he]

lemma readout_reserve (l : Link 4 n) :
    rotationBound (redistribute l (siteTest l)) ≤ 4 := by
  let v := redistribute l (siteTest l)
  have he : ∑ i, (v i)^2 ≤ 1 := by
    dsimp [v]
    rw [← add_sum_erase _ _ (mem_univ l),(at_source l).1,off_square]
    norm_num
  have hu (i) : |v i| ≤ 1 := by
    have hh := (single_le_sum (f := fun i => (v i)^2) (fun _ _ => sq_nonneg _) (mem_univ i)).trans he
    nlinarith only [hh,sq_abs (v i)]
  refine le_trans ?_ (mul_le_of_le_one_right (by norm_num : (0:ℝ) ≤ 4) he)
  rw [mul_sum]
  refine sum_le_sum fun i _ => ?_
  have h₃ : |v i|^3 ≤ (v i)^2 := by
    rw [pow_succ,sq_abs]
    exact mul_le_of_le_one_right (sq_nonneg _) (hu i)
  have h₄ : |v i|^4 ≤ (v i)^2 := by rw [pow_succ]; exact (mul_le_of_le_one_right
    (by positivity : 0 ≤ |v i|^3) (hu i)).trans h₃
  change 2*v i^2 + |v i|^3 + |v i|^4 ≤ 4*v i^2
  linarith only [h₃,h₄]

theorem cutoff (l : Link 4 n) (U : Field (doubleIndex n))
    (h : (mean U l).re ≤ 31/50) : stiffness (redistribute l (siteTest l)) U ≤ 1061/1000 := by
  let v := redistribute l (siteTest l)
  have hu : ∑ i ∈ univ.erase l, 2*v i^2 * pairing 1 (mean U i) ≤ 2*(14*(9/100)^2) := by
    rw [← off_square l, mul_sum]
    exact sum_le_sum fun i _ => mul_le_of_le_one_right (by positivity)
      (abs_le.mp ((abs_pairing_le 1 _).trans (norm_mean_le U i))).2
  unfold stiffness
  rw [←add_sum_erase _ _ (mem_univ l),(at_source l).1,pairing_real]
  dsimp only [v] at hu
  linarith only [h,hu]

end Endpoints


namespace Transverse

def basis (i : Fin 3) : ℍ :=
  ⟨0,if i=0 then 1 else 0,if i=1 then 1 else 0,if i.val=2 then 1 else 0⟩

lemma basis_norm (i : Fin 3) : ‖basis i‖ = 1 := by
  have he : ‖basis i‖*‖basis i‖ = 1 := by
    rw [← Quaternion.normSq_eq_norm_mul_self,Quaternion.normSq_def']
    fin_cases i <;> norm_num [basis]
  nlinarith only [he,norm_nonneg (basis i)]

def color (i : Fin 3) : Frame :=
  ⟨⟨matrix (basis i),matrix_mem _ (basis_norm i)⟩,by
    rw [scalar_eq_quaternion_re]
    have he : quaternion ⟨matrix (basis i),matrix_mem _ (basis_norm i)⟩ = basis i :=
      matrix_injective (matrix_quaternion _)
    rw [he]
    fin_cases i <;> rfl⟩

lemma color_pair (i : Fin 3) (q : ℍ) :
    tangentPair (color i) q 1 = ⟪basis i,q⟫_ℝ := by
  have he : generator (color i) = basis i := matrix_injective (matrix_quaternion _)
  rw [tangentPair,quaternion_one,mul_one,he]

lemma transverse (q : ℍ) :
    ‖q - q.re • (1:ℍ)‖ ≤ ∑ i, |tangentPair (color i) q 1| := by
  let f i := tangentPair (color i) q 1
  have hm : ‖q-q.re • (1:ℍ)‖^2=(f 0)^2+(f 1)^2+(f 2)^2 := by
    rw [← real_inner_self_eq_norm_sq,Quaternion.inner_def]
    simp only [f,color_pair,Quaternion.inner_def,Quaternion.re_mul]
    simp [basis]
    ring
  change _ ≤ ∑ i, |f i|
  rw [Fin.sum_univ_three]
  nlinarith only [hm,sq_abs (f 0),sq_abs (f 1),sq_abs (f 2),
    mul_nonneg (abs_nonneg (f 0)) (abs_nonneg (f 1)),
    mul_nonneg (abs_nonneg (f 0)) (abs_nonneg (f 2)),
    mul_nonneg (abs_nonneg (f 1)) (abs_nonneg (f 2)),
    show 0 ≤ |f 0| + |f 1| + |f 2| by positivity]

lemma axis_error (z : ℝ) (H : C(Field (doubleIndex n),ℝ)) (a : Frame) (l : Link 4 n)
    {g t β : ℝ} (hb : β*g^2=1) (hg : |g| ≤ 1) (ht : |t| ≤ 1) (U : Field (doubleIndex n)) :
    t*(4/g*tangentPair a (mean U l) 1) ≤ 6 + logRatio β z H (axis l a g t) U := by
  let v (i : Link 4 n) := if i=l then (1:ℝ) else 0
  have hc : current v a g U = 4/g*tangentPair a (mean U l) 1 := by
    simp [current,v,mul_ite,ite_mul]
  have hr : rotationBound v = 4 := by
    unfold rotationBound
    rw [sum_eq_single_of_mem l (mem_univ _)]
    · norm_num [v]
    · exact fun i _ hi => by simp [v,hi]
  have hs : stiffness v U ≤ 2 := by
    have hu := (abs_le.mp ((abs_pairing_le 1 _).trans (norm_mean_le U l))).2
    simpa [stiffness,v,ite_pow,mul_ite,ite_mul] using mul_le_mul_of_nonneg_left hu
      (show (0:ℝ) ≤ 2 by norm_num)
  have he : rotated v a g t = axis l a g t := by
    funext i
    by_cases h : i=l <;> simp [rotated,v,axis,WilsonOrderedLie.rotateLink,h]
  have h := (abs_le.mp (rotation_error z H a v hb hg ht U)).2
  rw [he,hc,hr] at h
  have h₁ : t^2 ≤ 1 := by simpa using pow_le_pow_left₀ (abs_nonneg t) ht 2
  linarith only [h,hg,h₁,mul_le_mul_of_nonneg_left hs (sq_nonneg t)]


lemma current_dominated (z : ℝ) (H : C(Field (doubleIndex n),ℝ)) (a : Frame) (l : Link 4 n)
    {g β : ℝ} (hb : β*g^2=1) (hg : |g| ≤ 1) (U : Field (doubleIndex n)) :
    4*|tangentPair a (mean U l) 1| ≤
      |g| * Real.exp 6 * (Real.exp (logRatio β z H (axis l a g 1) U) +
        Real.exp (logRatio β z H (axis l a g (-1)) U)) := by
  let X := 4/g*tangentPair a (mean U l) 1
  have hn : g ≠ 0 := by intro he; simp [he] at hb
  have he : |g| * |X| = 4*|tangentPair a (mean U l) 1| := by
    rw [← abs_mul,show g*X = 4*tangentPair a (mean U l) 1 by unfold X;field_simp,
      abs_mul,abs_of_pos (by norm_num : (0:ℝ)<4)]
  rw [← he,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  have he' : |X| ≤ Real.exp |X| := by linarith only [Real.add_one_le_exp |X|]
  refine he'.trans ?_
  rcases le_total 0 X with h|h
  · rw [abs_of_nonneg h,mul_add]
    refine le_add_of_le_of_nonneg ?_ (by positivity)
    rw [← exp_add]
    exact exp_le_exp.mpr (by simpa only [X,one_mul] using axis_error z H a l hb hg (by norm_num : |(1:ℝ)| ≤ 1) U)
  · rw [abs_of_nonpos h,mul_add]
    refine le_add_of_nonneg_of_le (by positivity) ?_
    rw [← exp_add]
    exact exp_le_exp.mpr (by simpa only [X,neg_one_mul] using axis_error z H a l hb hg (by norm_num : |(-1:ℝ)| ≤ 1) U)


def distance (l : Link 4 n) (w : History n) :=
  ‖mean w.1 l - (mean w.1 l).re • (1:ℍ)‖

theorem transverse_tail (z : ℝ) (H : C(Field (doubleIndex n),ℝ)) (B : Set (Field (doubleIndex n)))
    (l : Link 4 n) {g β : ℝ} (hb : β*g^2=1) (hg : |g| ≤ 1)
    (hr : ∀ i : Fin 3, ∀ t : ℝ, |t| = 1 → ratio β z H B (axis l (color i) g t) ≤ 2) :
    (phase β z H B).real {w | √|g|/2 ≤ distance l w} ≤ 6*Real.exp 6*√|g| := by
  let μ := phase β z H B
  let f (i : Fin 3) (t : ℝ) (w : History n) :=
    Real.exp (shiftedLog β z H (axis l (color i) g t) 1 w)
  have hi (i t) : Integrable (f i t) μ :=
    (continuous_shiftedLog _ _ _ _ _).rexp.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hu (i t) (ht : |t| = 1) : (∫ w, f i t w ∂μ) ≤ 2 :=
    (phase_ratio _ _ _ _ _).trans_le (hr i t ht)
  let F (i : Fin 3) w := |g| * Real.exp 6 * (f i 1 w + f i (-1) w)
  have hF (i) : Integrable (F i) μ := ((hi i 1).add (hi i (-1))).const_mul _
  have he (i) : (∫ w, F i w ∂μ) ≤ |g| * Real.exp 6 * 4 := by
    unfold F
    rw [integral_const_mul,integral_add (hi _ _) (hi _ _)]
    exact mul_le_mul_of_nonneg_left (by linarith only [hu i 1 abs_one,hu i (-1) (by norm_num)]) (by positivity)
  have hm : Continuous (distance l) := by
    have hc := (SU2WilsonAveragedPaths.continuous_mean l).comp
      (continuous_fst (Y := Field (doubleIndex (doubleIndex n))))
    exact (hc.sub ((Quaternion.continuous_re.comp hc).smul continuous_const)).norm
  have hh : Integrable (distance l) μ :=
    hm.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hd : 0 ≤ᵐ[μ] distance l := Eventually.of_forall fun _ => norm_nonneg _
  have hq : 4*(∫ w, distance l w ∂μ) ≤ 3*(|g| * Real.exp 6 * 4) := by
    rw [←integral_const_mul]
    refine (integral_mono (hh.const_mul 4) (integrable_finsetSum univ (fun i _ => hF i)) ?_).trans ?_
    · intro w
      refine (mul_le_mul_of_nonneg_left (transverse (mean w.1 l)) (by norm_num : (0:ℝ)≤4)).trans ?_
      rw [mul_sum]
      exact sum_le_sum fun i _ => by
        unfold F f
        rw [shiftedLog_one,shiftedLog_one]
        exact current_dominated z H (color i) l hb hg w.1
    · rw [integral_finsetSum univ (fun i _ => hF i)]
      simpa only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat] using
        sum_le_sum (s := univ) (fun i _ => he i)
  have hp : 0 < √|g| := Real.sqrt_pos.mpr (abs_pos.mpr (by intro h; simp [h] at hb))
  apply le_of_mul_le_mul_left _ hp
  rw [←mul_assoc,mul_comm (√|g|) (6*Real.exp 6),mul_assoc,← sq,Real.sq_sqrt (abs_nonneg _)]
  linarith only [hq,mul_meas_ge_le_integral_of_nonneg hd hh (√|g|/2)]

end Transverse


namespace Variation

/-- It suffices to control a single worst link at each volume.
There is no uniformity requirement on the location of that link. -/
lemma stencil {n : ℕ → ℕ} (d : ∀ j, Variation (n j)) {K ρ : ℝ} (hd : ∀ j, (d j).Bounded K)
    (g : ℕ → ℝ) (μ : ∀ j, Measure (History (n j))) [∀ j, IsFiniteMeasure (μ j)]
    (hr : ∀ l : ∀ j, Link 4 (n j), Tendsto (fun j => (μ j).real
      {w | (mean w.1 (l j)).re ≤ ρ}) atTop (𝓝 0))
    (hi : ∀ l : ∀ j, Link 4 (n j), Tendsto (fun j => (μ j).real
      {w | √|g j|/2 ≤ Transverse.distance (l j) w}) atTop (𝓝 0)) :
    Tendsto (fun j => (μ j).real ((d j).region ρ (√|g j|/2))ᶜ) atTop (𝓝 0) := by
  let D (j : ℕ) (i : Link 4 (n j)) : Set (History (n j)) :=
    {w | (mean w.1 i).re ≤ ρ} ∪ {w | √|g j|/2 ≤ Transverse.distance i w}
  choose l _ hl using fun j => Finset.exists_max_image (univ : Finset (Link 4 (n j)))
    (fun i => (μ j).real (D j i)) univ_nonempty
  have he := ((hr l).add (hi l)).const_mul K
  rw [zero_add,mul_zero] at he
  refine squeeze_zero (fun _ => measureReal_nonneg) (fun j => ?_) he
  have hs : ((d j).region ρ (√|g j|/2))ᶜ ⊆ ⋃ i ∈ (d j).S, D j i := by
    intro w hw
    by_contra hn
    simp only [Set.mem_iUnion,not_exists] at hn
    apply hw
    intro i hu
    exact ⟨le_of_not_ge fun h => hn i hu (Or.inl h),le_of_not_ge fun h => hn i hu (Or.inr h)⟩
  refine (measureReal_mono (μ := μ j) hs (measure_ne_top _ _)).trans ((measureReal_biUnion_finset_le _ _).trans ?_)
  refine (sum_le_sum (g := fun _ => (μ j).real (D j (l j))) fun i _ =>
    hl j i (mem_univ i)).trans ?_
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul (hd j).size (measureReal_union_le _ _) measureReal_nonneg (hd j).nonneg


lemma gauge_ratio (β z : ℝ) (A : Finset (Face n)) (P : Face n → C(ℝ,ℝ))
    (l : Link 4 n) (f : Site 4 n → ℝ) (a : Frame) (g t : ℝ) :
    ratio β z (scores β P A) (activated A) (rotated (redistribute l f) a g t) =
      ratio β z (scores β P A) (activated A) (axis l a g t) := by
  rw [rotated_redistribute]
  unfold ratio
  rw [setIntegral_weight_gauge _ _ _ _ _ _ (activated_measurable A)]
  intro G U
  simp only [activated,Set.mem_ofPred_eq,SU2WilsonAssembly.ScaleTwo.plaquetteAction_gauge]

lemma axis_cutoff {n : ℕ → ℕ} (β g z : ℕ → ℝ) (hg : Tendsto g atTop (𝓝 0))
    (hb : ∀ j, β j * (g j)^2 = 1) (l : ∀ j, Link 4 (n j))
    (A : ∀ j, Finset (Face (n j))) (P : ∀ j, Face (n j) → C(ℝ,ℝ)) {κ : ℝ} (hk : 0 < κ)
    (hu : ∀ i : Fin 3, ∀ t ∈ Set.Icc (-1:ℝ) 1, Tendsto (fun j =>
      ratio (β j) (z j) (scores (β j) (P j) (A j)) (activated (A j))
        (axis (l j) (Transverse.color i) (g j) t)) atTop (𝓝 (Real.exp (-t^2*κ)))) :
    Tendsto (fun j => (phase (β j) (z j) (scores (β j) (P j) (A j)) (activated (A j))).real
      {w | √|g j|/2 ≤ Transverse.distance (l j) w}) atTop (𝓝 0) := by
  have he (t : ℝ) (ht : t ∈ Set.Icc (-1:ℝ) 1) :
      ∀ᶠ j in atTop, ∀ i : Fin 3,
      ratio (β j) (z j) (scores (β j) (P j) (A j)) (activated (A j))
        (axis (l j) (Transverse.color i) (g j) t) < 2 := by
    have hl : Real.exp (-t^2*κ) ≤ 1 :=
      exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) hk.le)
    exact Filter.eventually_all.mpr fun i => (hu i _ ht).eventually
      (gt_mem_nhds (hl.trans_lt (by norm_num)))
  have ht : Tendsto (fun j => 6*Real.exp 6*√|g j|) atTop (𝓝 0) := by
    simpa using hg.abs.sqrt.const_mul (6*Real.exp 6)
  refine squeeze_zero' (Eventually.of_forall fun _ => measureReal_nonneg) ?_ ht
  filter_upwards [he 1 (by norm_num),he (-1) (by norm_num),
    hg.abs.eventually (gt_mem_nhds (by norm_num : |(0:ℝ)| < 1))] with j hj hj' h
  apply Transverse.transverse_tail _ _ _ _ (hb j) h.le
  intro i t hu'
  rcases le_total 0 t with hh|hh
  · rw [abs_of_nonneg hh] at hu'
    rw [hu']
    exact (hj i).le
  · rw [abs_of_nonpos hh] at hu'
    rw [show t = -1 by linarith]
    exact (hj' i).le


lemma origin_stiffness (l : Link 4 n) (U : Field (doubleIndex n)) :
    stiffness (redistribute l 0) U = 2*(SU2WilsonAveragedPaths.mean U l).re := by
  simp [stiffness,redistribute,ite_pow,zero_pow,mul_ite,ite_mul,pairing_real]

lemma origin_bound (l : Link 4 n) : rotationBound (redistribute l 0) ≤ 4 := by
  norm_num [rotationBound,redistribute,ite_pow,zero_pow,mul_ite,apply_ite _root_.abs,
    Finset.sum_add_distrib]

/-- A motion test also requires a regular output mean on the
chosen link. All three conditions concern the same joint field. -/
def rejected (d : Variation n) (l : Link 4 n) (g γ ρ : ℝ) : Set (History n) :=
  {w | d.quadratic w ≤ γ} ∪ ({w | (mean w.1 l).re ≤ ρ} ∪
    {w | √|g|/2 ≤ Transverse.distance l w})

/-- Vanishing of the three-point contrasts forces the unmarked-link
inequality at coexistence. The regularity cutoff can be chosen
strictly between zero and half the stiffness. The only assumed Gaussian limit is on
the nonactivated complement for a single output link in the
original readout. The event, scores, both kernels, tilt and
integrated history are the actual Wilson ones. -/
theorem unmarked_stiffness {n : ℕ → ℕ} {r β z g : ℕ → ℝ} {m q κ γ K : ℝ}
    (A : ∀ j, Finset (Face (n j))) (P : ∀ j, Face (n j) → C(ℝ,ℝ))
    (d : ∀ j, Variation (n j)) (hd : ∀ j, (d j).Bounded K) (ha : ∀ j, Unmarked (A j) (d j).b)
    (l : ∀ j, Link 4 (n j)) (f : ∀ j, Site 4 (n j) → ℝ)
    (hv : ∀ j, (d j).v = redistribute (l j) (f j))
    (hm : 0 < m) (hr : Tendsto r atTop atTop) (hg : Tendsto g atTop (𝓝 0))
    (hβ : Tendsto β atTop atTop) (hb : ∀ j, β j * g j^2 = 1)
    (hw : ∀ᶠ j in atTop,
      (doubleIndex (doubleIndex (n j)):ℝ)+3 ≤ (r j)^4 ∧ (r j)^18 ≤ β j)
    (hz : ∀ᶠ j in atTop, z j ∈ Set.Icc (0:ℝ) 1)
    (hp : ∀ j, RegularScores (β j) (P j) (A j) ∧ ((A j).card:ℝ) ≤ m ∧ 0 < β j)
    (hprice : ∀ (i : ∀ j, Link 4 (n j)) (a : ℕ → Frame),
      ∀ σ : ℝ, |σ| = 1 → VanishingContrast (fun j => σ*g j)
        (fun j => probe (i j) (a j) (σ*g j) (β j) (z j) (scores (β j) (P j) (A j))))
    (hq : q ∈ Set.Ioo (0:ℝ) 1) (hk : γ < κ) {ρ : ℝ} (hρ : 0 < ρ) (hκ : 2*ρ < κ)
    (h₀ : Tendsto (fun j => (tilted (β j) (z j) 1 (scores (β j) (P j) (A j))).real
      (activated (A j))) atTop (𝓝 q))
    (hcomp : ∀ (i : ∀ j, Link 4 (n j)) (a : ℕ → Frame), ∀ t ∈ Set.Icc (-1:ℝ) 1,
      Tendsto (fun j =>
        ratio (β j) (z j) (scores (β j) (P j) (A j)) (activated (A j))ᶜ
          (axis (i j) (a j) (g j) t)) atTop (𝓝 (Real.exp (-t^2*κ)))) :
    Tendsto (fun j => (phase (β j) (z j) (scores (β j) (P j) (A j))
      (activated (A j))).real ((d j).rejected (l j) (g j) γ ρ)) atTop (𝓝 0) := by
  let H j := scores (β j) (P j) (A j)
  let μ j := phase (β j) (z j) (H j) (activated (A j))
  have hm' (i : ∀ j, Link 4 (n j)) (a : ℕ → Frame) (t : ℝ) (ht : t ∈ Set.Icc (-1:ℝ) 1) :
      Tendsto (fun j => ratio (β j) (z j) (H j) (activated (A j))
        (axis (i j) (a j) (g j) t)) atTop (𝓝 (Real.exp (-t^2*κ))) := by
    refine match_ratio n β z H (fun j => axis (i j) (a j) (g j) t) (fun j => activated (A j))
      (fun j => activated_measurable _) hq h₀ ?_ (hcomp i a t ht)
    refine (gauge_activation i a (fun _ _ => 0) A P hm hr hg hβ hb hw hz hp
      (hprice i a) hq h₀ t ht).congr fun j => ?_
    exact (gauge_readout _ _ _ _ _ _ _ _ _).1
  have hr' (i : ∀ j, Link 4 (n j)) :
      Tendsto (fun j => (μ j).real {w | (mean w.1 (i j)).re ≤ ρ}) atTop (𝓝 0) := by
    let a : ℕ → Frame := fun _ => Transverse.color 0
    let v j := redistribute (i j) 0
    have hc := gauge_stiffness i a (fun _ => 0) A P hm hr hg hβ hb hw hz hp
      (fun j => origin_bound (i j)) (hprice i a) hq hκ h₀ (hcomp i a)
    refine squeeze_zero (fun _ => measureReal_nonneg) (fun j => ?_) hc
    let S := {U | stiffness (v j) U ≤ 2*ρ}
    have hs : MeasurableSet S := measurableSet_le (continuous_stiffness _).measurable measurable_const
    refine (measureReal_mono (μ := μ j) (s₂ := S ×ˢ Set.univ) ?_ (measure_ne_top _ _)).trans_eq
      (phase_real _ _ _ (activated_measurable _) hs)
    exact fun w h => ⟨by simpa only [S,Set.mem_ofPred_eq,v,origin_stiffness] using
      mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ) ≤ 2),Set.mem_univ _⟩
  have hi (i : ∀ j, Link 4 (n j)) :
      Tendsto (fun j => (μ j).real {w | √|g j|/2 ≤ Transverse.distance (i j) w}) atTop (𝓝 0) :=
    axis_cutoff β g z hg hb i A P (by linarith only [hκ,hρ] : 0 < κ)
      (fun k => hm' i (fun _ => Transverse.color k))
  have hu : Tendsto (fun j => (μ j).real {w | (d j).quadratic w ≤ γ}) atTop (𝓝 0) := by
    refine stiffness_test hρ hk n A P d hd ha β g z hg hβ hb (stencil d hd g μ hr' hi) ?_
    intro t ht
    refine (hm' l (fun j => (d j).a) t ht).congr fun j => ?_
    dsimp only
    rw [hv j,gauge_ratio]
  have hx := hu.add ((hr' l).add (hi l))
  rw [zero_add,zero_add] at hx
  refine squeeze_zero (fun _ => measureReal_nonneg) (fun j => ?_) hx
  exact (measureReal_union_le _ _).trans (add_le_add le_rfl (measureReal_union_le _ _))

end Variation

section Coexistence

open WilsonCollectiveResponse (peaks)
open SU2WilsonAveragedClassical (classicalAction softPenalty_nonneg
  jointCost_ge_classicalAction jointCost_eq_log_density)

/-- Exponent relative to both peaks, before the two nonnegative
radial costs are added. -/
def excess (β z : ℝ) (H : C(Field (doubleIndex n),ℝ)) (w : History n) :=
  β * energy 1 w.1 w.2 - z * H w.1

theorem excess_le {β z : ℝ} (hβ : 0 ≤ β) (H : C(Field (doubleIndex n),ℝ))
    (w : History n) :
    excess β z H w ≤ peaks (doubleIndex n) β + peaks n β - log (jointWeight β z H 1 w) := by
  have hc := jointCost_ge_classicalAction hβ (by norm_num : (0:ℝ) ≤ 4) w.1 w.2
  rw [jointCost_eq_log_density,
      Real.log_mul (wilsonDensity_pos _ _ _).ne' (SU2WilsonAveragedBlock.density_pos _ _ _).ne'] at hc
  have ht := (kernel_interval hβ (1 : Field n) w.1).1
  unfold peaks at ht
  rw [joint_log,excess,energy]
  unfold peaks
  linarith only [hc,ht]

lemma overhead_gt {β z : ℝ} (hβ : 0 < β) (hz : z ∈ Set.Icc (0:ℝ) 1)
    {P : Face n → C(ℝ,ℝ)} {A : Finset (Face n)} (hP : RegularScores β P A)
    (hh : (tilted β z 1 (scores β P A)).real (activated A) = 1/2) :
    -1 < overhead β z 1 (scores β P A) := by
  have hs := hP.separation hβ (m := (A.card:ℝ)) le_rfl
  have ha (U : Field (doubleIndex n)) (hu : U ∉ activated A) (W) :
      β*0 + z*scores β P A U ≤ β*classicalAction 4 U W := by
    have hc : 0 ≤ classicalAction 4 U W := add_nonneg
      (SU2WilsonAssembly.ScaleTwo.totalAction_nonneg _ _) (mul_nonneg (by norm_num) (softPenalty_nonneg _ _))
    have ht := (div_le_iff₀ hβ).mp (hs.small U hu W)
    nlinarith only [mul_nonneg hβ.le hc,mul_le_mul_of_nonneg_left ht hz.1,
      mul_le_mul_of_nonneg_right hz.2 (mul_nonneg hβ.le hc)]
  have he := ENNReal.toReal_mono ENNReal.ofReal_ne_top
    (event_bound hβ.le 1 (scores β P A) (activated_measurable A).compl ha)
  rw [ENNReal.toReal_ofReal (exp_pos _).le,mul_zero,sub_zero] at he
  change (tilted β z 1 (scores β P A)).real (activated A)ᶜ ≤ _ at he
  rw [probReal_compl_eq_one_sub (activated_measurable _),hh] at he
  by_contra! h
  have hm := he.trans (exp_le_exp.mpr h)
  rw [Real.exp_neg,← one_div,le_div_iff₀ (exp_pos _)] at hm
  linarith only [hm,Real.exp_one_gt_d9]

/-- At probability one half, the tilted action cannot be far below
zero on *any* history, even one whose middle field is exceptional. -/
theorem coexistence_floor {β z : ℝ} (hβ : 0 < β) (hz : z ∈ Set.Icc (0:ℝ) 1)
    {P : Face n → C(ℝ,ℝ)} {A : Finset (Face n)} (hP : RegularScores β P A)
    (hl : ∀ p ∈ A, Subtraction β (P p))
    (hh : (tilted β z 1 (scores β P A)).real (activated A) = 1/2)
    (w : History n) :
    -(readoutPrice n β + 1) < excess β z (scores β P A) w := by
  unfold excess
  linarith only [overhead_gt hβ hz hP hh,scores_trial hβ hz 1 P A hl w.1 w.2]

/-- At least half the activated mass has excess at most the evaluation
price plus two. A further collection of tests can exclude any subset of
conditional measure at most one half, including tests on the fine field. -/
theorem select_phase {β z : ℝ} (hβ : 0 < β) (hz : z ∈ Set.Icc (0:ℝ) 1)
    {P : Face n → C(ℝ,ℝ)} {A : Finset (Face n)} (hP : RegularScores β P A)
    (hh : (tilted β z 1 (scores β P A)).real (activated A) = 1/2)
    {T : Set (History n)} (ht : (phase β z (scores β P A) (activated A)).real T ≤ 1/2) :
    ∃ w : History n, w.1 ∈ activated A ∧ w ∉ T ∧
      excess β z (scores β P A) w < readoutPrice n β + 2 := by
  let H := scores β P A
  let B := activated A
  let Z := ∫ U, weight β z 1 H U
  have hp : 0 < Z := WilsonBlockElimination.partition_pos volume _ (weight_pos β z 1 H)
  have he : (∫ U in B, weight β z 1 H U) = 1/2 * Z := by
    rw [tilted_real _ _ _ _ (activated_measurable A)] at hh
    exact (div_eq_iff hp.ne').mp hh
  have ho : overhead β z 1 H ≤ readoutPrice n β := hP.identity_overhead hβ hz
  let μ := phase β z H B
  let S := {w : History n | jointWeight β z H 1 w ≤ Real.exp (-2)*Z}
  have hB := activated_measurable A
  have hs : MeasurableSet S := measurableSet_le
    (jointWeight β z H 1).continuous.measurable measurable_const
  have hμ : μ.real S < 1/2 := by
    have hf := phase_setIntegral β z H B hs (fun _ => 1)
    simp only [integral_const,measureReal_restrict_apply MeasurableSet.univ,Set.univ_inter,
      smul_eq_mul,mul_one,he] at hf
    rw [show μ.real S = _ from hf,div_lt_iff₀ (by positivity)]
    have hi : IntegrableOn (jointWeight β z H 1) (S ∩ (B ×ˢ Set.univ)) volume :=
      ((jointWeight β z H 1).continuous.integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)).integrableOn
    refine (setIntegral_mono_on hi (integrable_const (Real.exp (-2)*Z))
      (hs.inter (hB.prod MeasurableSet.univ)) (fun w hw => hw.1)).trans_lt ?_
    rw [integral_const,measureReal_restrict_apply MeasurableSet.univ,Set.univ_inter,smul_eq_mul]
    refine (mul_le_of_le_one_left (show 0 ≤ Real.exp (-2)*Z by positivity) measureReal_le_one).trans_lt ?_
    rw [← mul_assoc,Real.exp_neg,show (2:ℝ) = 1+1 by norm_num,Real.exp_add]
    refine mul_lt_mul_of_pos_right ?_ hp
    rw [← one_div,div_lt_iff₀ (by positivity)]
    nlinarith only [Real.exp_one_gt_d9]
  have hu : μ.real (B ×ˢ Set.univ) = 1 := by
    rw [phase_real _ _ H hB hB,Measure.real,_root_.ProbabilityTheory.cond_apply hB,
      Set.inter_self,ENNReal.toReal_mul,ENNReal.toReal_inv]
    change ((tilted β z 1 (scores β P A)).real (activated A))⁻¹ *
      (tilted β z 1 (scores β P A)).real (activated A) = 1
    rw [hh]; norm_num
  have hx : ¬B ×ˢ (Set.univ : Set (Field (doubleIndex (doubleIndex n)))) ⊆ S ∪ T := by
    intro h
    have hc := (measureReal_mono (μ := μ) h (measure_ne_top _ _)).trans (measureReal_union_le S T)
    change μ.real T ≤ 1/2 at ht
    linarith only [hu,hc,hμ,ht]
  obtain ⟨w,hw,h'⟩ := Set.not_subset.mp hx
  refine ⟨w,hw.1,fun h => h' (Or.inr h),(excess_le hβ.le H w).trans_lt ?_⟩
  have hl : Real.exp (-2)*Z < jointWeight β z H 1 w :=
    not_le.mp fun h => h' (Or.inl h)
  have hm := Real.log_lt_log (by positivity) hl
  rw [Real.log_mul (exp_pos _).ne' hp.ne',Real.log_exp] at hm
  change peaks (doubleIndex n) β + peaks n β - log Z ≤ _ at ho
  linarith only [ho,hm]

/-- Simultaneous selection for countably many tests whose probabilities
of failure tend to zero. This uses no convergence of the posteriors
on the changing lattices. The excess is controlled on the selected
joint configuration and from below on every competing configuration. -/
theorem coexistence_history {n : ℕ → ℕ} {β z : ℕ → ℝ}
    (A : ∀ j, Finset (Face (n j))) (P : ∀ j, Face (n j) → C(ℝ,ℝ))
    (hβ : ∀ j, 0 < β j) (hz : ∀ j, z j ∈ Set.Icc (0:ℝ) 1)
    (hp : ∀ j, RegularScores (β j) (P j) (A j))
    (hl : ∀ j, ∀ p ∈ A j, Subtraction (β j) (P j p))
    (hh : ∀ j, (tilted (β j) (z j) 1 (scores (β j) (P j) (A j))).real (activated (A j)) = 1/2)
    (T : ℕ → ∀ j, Set (History (n j)))
    (ht : ∀ i, Tendsto (fun j => (phase (β j) (z j) (scores (β j) (P j) (A j))
      (activated (A j))).real (T i j)) atTop (𝓝 0)) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∃ w : ∀ k, History (n (σ k)),
      (∀ k, (w k).1 ∈ activated (A (σ k)) ∧
        excess (β (σ k)) (z (σ k)) (scores (β (σ k)) (P (σ k)) (A (σ k))) (w k) <
          readoutPrice (n (σ k)) (β (σ k)) + 2 ∧
        ∀ v, -(readoutPrice (n (σ k)) (β (σ k)) + 1) <
          excess (β (σ k)) (z (σ k)) (scores (β (σ k)) (P (σ k)) (A (σ k))) v) ∧
      ∀ i, ∀ᶠ k in atTop, w k ∉ T i (σ k) := by
  let μ j := phase (β j) (z j) (scores (β j) (P j) (A j)) (activated (A j))
  have hs (k : ℕ) : ∀ᶠ j in atTop, (μ j).real (⋃ i ∈ range k, T i j) ≤ 1/2 := by
    have hc : Tendsto (fun j => ∑ i ∈ range k, (μ j).real (T i j)) atTop (𝓝 0) := by
      simpa using tendsto_finsetSum (range k) (fun i _ => ht i)
    filter_upwards [hc.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2))] with j hj
    exact (measureReal_biUnion_finset_le (range k) (fun i => T i j)).trans hj.le
  obtain ⟨σ,hσ,h⟩ := extraction_forall_of_eventually hs
  have hw (k : ℕ) := select_phase (hβ _) (hz _) (hp _) (hh _) (h k)
  choose w hw₁ hw₂ hw₃ using hw
  refine ⟨σ,hσ,w,fun k => ⟨hw₁ k,hw₃ k,coexistence_floor
    (hβ _) (hz _) (hp _) (hl _) (hh _)⟩,fun i => ?_⟩
  filter_upwards [eventually_gt_atTop i] with k hk
  exact fun ha => hw₂ k (Set.mem_iUnion₂.mpr ⟨i,mem_range.mpr hk,ha⟩)

/-- The selected history inherits a quantitative energy bound from
any competing trial, provided only that its score cannot be too much
larger. The tilt need not be known. -/
theorem coexistence_ceiling {β z : ℝ} (hβ : 0 < β) (hz : z ∈ Set.Icc (0:ℝ) 1)
    {H : C(Field (doubleIndex n),ℝ)} {w v : History n}
    (hw : excess β z H w < readoutPrice n β + 2)
    (hv : -(readoutPrice n β + 1) < excess β z H v)
    (hsize : 2*readoutPrice n β + 3 ≤ β/1000)
    (he : energy 1 v.1 v.2 ≤ 6981586/1000000)
    (hf : H w.1 ≤ H v.1 + (31/1000)*β) :
    energy 1 w.1 w.2 < 7014/1000 := by
  apply lt_of_mul_lt_mul_left _ hβ.le
  unfold excess at hw hv
  linarith only [hw,hv,hsize,mul_le_mul_of_nonneg_left he hβ.le,
    mul_le_mul_of_nonneg_left hf hz.1,mul_le_mul_of_nonneg_right hz.2 hβ.le,hβ]

open SU2WilsonAveragedPaths (mean)

/-- Vanishing three-point contrasts at the coexistence tilts
would give a *single* sequence of almost minimizing activated histories
passing each prescribed local motion test eventually. A countable list
allows rational probes on every finite stencil and a sequence of strict
thresholds tending up to the Gaussian coefficient. -/
theorem invisible_histories {n : ℕ → ℕ} {r β z g : ℕ → ℝ} {m κ : ℝ}
    (A : ∀ j, Finset (Face (n j))) (P : ∀ j, Face (n j) → C(ℝ,ℝ))
    (hm : 0 < m) (hr : Tendsto r atTop atTop) (hg : Tendsto g atTop (𝓝 0))
    (hβ : Tendsto β atTop atTop) (hb : ∀ j, β j * g j^2 = 1)
    (hw : ∀ᶠ j in atTop,
      (doubleIndex (doubleIndex (n j)):ℝ)+3 ≤ (r j)^4 ∧ (r j)^18 ≤ β j)
    (hz : ∀ j, z j ∈ Set.Icc (0:ℝ) 1)
    (hp : ∀ j, RegularScores (β j) (P j) (A j) ∧ ((A j).card:ℝ) ≤ m ∧ 0 < β j)
    (hl : ∀ j, ∀ p ∈ A j, Subtraction (β j) (P j p))
    (hprice : ∀ (i : ∀ j, Link 4 (n j)) (a : ℕ → Frame),
      ∀ σ : ℝ, |σ| = 1 → VanishingContrast (fun j => σ*g j)
        (fun j => probe (i j) (a j) (σ*g j) (β j) (z j) (scores (β j) (P j) (A j))))
    {ρ : ℝ} (hρ : 0 < ρ) (hκ : 2*ρ < κ)
    (hh : ∀ j, (tilted (β j) (z j) 1 (scores (β j) (P j) (A j))).real (activated (A j)) = 1/2)
    (hcomp : ∀ (i : ∀ j, Link 4 (n j)) (a : ℕ → Frame), ∀ t ∈ Set.Icc (-1:ℝ) 1,
      Tendsto (fun j =>
        ratio (β j) (z j) (scores (β j) (P j) (A j)) (activated (A j))ᶜ
          (axis (i j) (a j) (g j) t)) atTop (𝓝 (Real.exp (-t^2*κ))))
    (d : ℕ → ∀ j, Variation (n j)) (K γ : ℕ → ℝ)
    (l : ℕ → ∀ j, Link 4 (n j)) (f : ℕ → ∀ j, Site 4 (n j) → ℝ)
    (hd : ∀ i j, (d i j).Bounded (K i)) (ha : ∀ i j, Unmarked (A j) (d i j).b)
    (hv : ∀ i j, (d i j).v = redistribute (l i j) (f i j))
    (hk : ∀ i, γ i < κ) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∃ w : ∀ k, History (n (σ k)),
      (∀ k, (w k).1 ∈ activated (A (σ k)) ∧
        excess (β (σ k)) (z (σ k)) (scores (β (σ k)) (P (σ k)) (A (σ k))) (w k) <
          readoutPrice (n (σ k)) (β (σ k)) + 2 ∧
        ∀ v, -(readoutPrice (n (σ k)) (β (σ k)) + 1) <
          excess (β (σ k)) (z (σ k)) (scores (β (σ k)) (P (σ k)) (A (σ k))) v) ∧
      ∀ i, ∀ᶠ k in atTop,
        γ i < (d i (σ k)).quadratic (w k) ∧
        ρ < (mean (w k).1 (l i (σ k))).re ∧
        Transverse.distance (l i (σ k)) (w k) < √|g (σ k)|/2 := by
  let H j := scores (β j) (P j) (A j)
  let μ j := phase (β j) (z j) (H j) (activated (A j))
  let T i j := (d i j).rejected (l i j) (g j) (γ i) ρ
  have hq : (1/2:ℝ) ∈ Set.Ioo (0:ℝ) 1 := by norm_num
  have h₀ : Tendsto (fun j => (tilted (β j) (z j) 1 (H j)).real (activated (A j)))
      atTop (𝓝 (1/2)) := tendsto_const_nhds.congr fun j => (hh j).symm
  have hz' := Eventually.of_forall (f := atTop) hz
  have he (i : ℕ) : Tendsto (fun j => (μ j).real (T i j)) atTop (𝓝 0) :=
    Variation.unmarked_stiffness A P (d i) (hd i) (ha i) (l i) (f i) (hv i)
      hm hr hg hβ hb hw hz' hp hprice hq (hk i) hρ hκ h₀ hcomp
  obtain ⟨σ,hσ,w,hs,ht⟩ := coexistence_history A P (fun j => (hp j).2.2) hz
    (fun j => (hp j).1) hl hh T he
  refine ⟨σ,hσ,w,hs,fun i => ?_⟩
  filter_upwards [ht i] with k hk'
  simpa only [T,Variation.rejected,Set.mem_union,Set.mem_ofPred_eq,not_or,not_le] using hk'

end Coexistence

end Readout

end Mettapedia.QuantumTheory.YangMills.WilsonExterior
