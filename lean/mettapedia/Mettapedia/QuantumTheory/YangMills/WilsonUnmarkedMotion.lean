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
theorem movingMean_expansion {u β δ : ℕ → ℝ} {K ε : ℝ} (hK : 0 ≤ K) (hε : 0 < ε)
    (hu : Tendsto u atTop (𝓝 0)) (hβ : Tendsto β atTop atTop)
    (hs : ∀ j, β j * (u j)^2 = 1) (hδ : Tendsto δ atTop (𝓝 0)) :
    ∀ᶠ j in atTop, ∀ {n : ℕ} (c : Middle n → Frame) (b : Middle n → ℝ)
      (a : Frame) (v : Link 4 n → ℝ) (i : Link 4 n) (U : Field (doubleIndex n)) (t : ℝ),
      |t| ≤ 1 → (∀ l, |b l| ≤ K) → |v i| ≤ K →
      let M := mean U i
      let V := shifts c b (u j*t) * U
      let B := velocity (movingMean c b a v i) U
      3/5 ≤ M.re → ‖M - M.re • (1:ℍ)‖ ≤ δ j →
      |log (rho (4*β j) (mean V i) (rotated v a (u j) t i)) -
        log (rho (4*β j) M 1) + t*(4/u j*softSlope M B) +
        t^2*transverseCost M.re B| ≤ ε := by
  filter_upwards [uniform_motion (max (11*K) ((11*K)^2)) hu hβ hs hδ hε] with j hj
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

end Readout

end Mettapedia.QuantumTheory.YangMills.WilsonExterior
