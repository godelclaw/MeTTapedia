import Mettapedia.QuantumTheory.YangMills.WilsonExterior
import Mettapedia.QuantumTheory.YangMills.SU2WilsonAveragedNormalizerExtraction

/-!
# Thermal variations away from marked Wilson plaquettes

This develops the motion test for the normalized SU(2) kernel.
The expansion retains its full radial correction and the ordered
quaternion product. The coefficients of the linear terms can diverge
with the coupling. Only the quadratic terms have to converge.

In a frame with identity readout the one-link estimate is uniform as
the mean approaches the real interval [3/5,1]. It allows a bounded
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

/-- The measured kernel, including its radial normalization. Both means
are in the closed unit ball. A converging second-order term does not
affect the limit at a positive real mean. -/
theorem log_motion_limit {D : ℝ} (hd : 1/2 < D) {u β : ℕ → ℝ}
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
  have hp : 0 < D := by linarith
  have hh : ‖D • (1:ℍ)‖ = D := by simp [norm_smul,abs_of_pos hp]
  have hm' := hm.norm
  rw [hh] at hm'
  have hn := (hm.add (hu.smul (hb.add (hu.smul ht)))).norm
  simp only [← he,zero_smul,add_zero,hh] at hn
  have hv := (((second_limit hp hu hm hb ht).const_mul (-4)).add
    (radial_limit hd hβ hm' (Eventually.of_forall hr))).sub
    (radial_limit hd hβ hn (Eventually.of_forall hr'))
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
theorem uniform_motion (K : ℝ) {u β δ : ℕ → ℝ}
    (hu : Tendsto u atTop (𝓝 0)) (hβ : Tendsto β atTop atTop)
    (hs : ∀ j, β j * (u j)^2 = 1) (hδ : Tendsto δ atTop (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ j in atTop, ∀ M N B T : ℍ, N = M + u j • (B + u j • T) →
      ‖M‖ ≤ 1 → ‖N‖ ≤ 1 → 3/5 ≤ M.re → ‖M - M.re • (1:ℍ)‖ ≤ δ j →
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
  have hd : (1:ℝ)/2 < m.re := lt_of_lt_of_le (by norm_num : (1:ℝ)/2 < 3/5)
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

end Readout

end Mettapedia.QuantumTheory.YangMills.WilsonExterior
