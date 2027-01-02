module

public import Mathlib.Analysis.Calculus.ContDiff.Convolution
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
public import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The transport commutator in partially diffusive comparison

Constantin--Ignatova--Vicol, arXiv:2609.20803v2, Lemma 3.3, smooth the
bounded limiting vorticity in space. The transport commutator retains the
weak divergence of the drift; the lifted five-dimensional drift need not
be divergence free.

The kernel below acts on a locally integrable scalar without differentiating
it. Its cancellation on constants is the mechanism behind convergence at
Lebesgue points. The distributional time equation, time traces and the
positive-part energy argument are separate steps of the comparison proof.
-/

@[expose] public section

noncomputable section

namespace Mettapedia.FluidDynamics.NavierStokes.CIVTransportCommutator

open Set Filter Function MeasureTheory ContinuousLinearMap
open scoped Topology Convolution

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {μ : Measure E} [μ.IsAddHaarMeasure]

/-- The usual weak divergence identity, tested against compactly supported
`C¹` scalar functions. It does not assert a comparison principle. -/
def HasWeakDivergence (B : E → E) (d : E → ℝ) (μ : Measure E) : Prop :=
  ∀ ψ : E → ℝ, ContDiff ℝ 1 ψ → HasCompactSupport ψ →
    (∫ y, fderiv ℝ ψ y (B y) + ψ y * d y ∂μ) = 0

/-- The commutator kernel for spatial smoothing. The second term is
essential when the drift has nonzero divergence. -/
def transportKernel (B : E → E) (d η : E → ℝ) (x y : E) : ℝ :=
  fderiv ℝ η (x - y) (B x - B y) + η (x - y) * d y

private theorem integral_directional_derivative_zero {η : E → ℝ}
    (hη : ContDiff ℝ 1 η) (hc : HasCompactSupport η) (v : E) :
    (∫ y, fderiv ℝ η y v ∂μ) = 0 := by
  have hi : Integrable (fun y => fderiv ℝ η y v) μ :=
    ((hη.continuous_fderiv one_ne_zero).clm_apply continuous_const).integrable_of_hasCompactSupport
      (hc.fderiv_apply ℝ v)
  have h := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (μ := μ) (f := fun _ : E => (1 : ℝ)) (g := η) (v := v)
    (by simp)
    (by simpa using hi)
    (by simpa using hη.continuous.integrable_of_hasCompactSupport hc)
    (fun _ _ => differentiableAt_const _)
    (fun _ _ => hη.differentiable one_ne_zero |>.differentiableAt)
  simpa using h

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem pulled_fderiv {η : E → ℝ} (hη : ContDiff ℝ 1 η) (x y v : E) :
    fderiv ℝ (fun z => η (x - z)) y v = -fderiv ℝ η (x - y) v := by
  have h := ((hη.differentiable one_ne_zero).differentiableAt.hasFDerivAt).comp y
    ((hasFDerivAt_const x y).sub (hasFDerivAt_id y))
  simpa using! congrArg (fun L : E →L[ℝ] ℝ => L v) h.fderiv

omit [FiniteDimensional ℝ E] in
private theorem integrable_derivative_drift {B : E → E} {η : E → ℝ}
    (hB : Continuous B) (hη : ContDiff ℝ 1 η) (hc : HasCompactSupport η) (x : E) :
    Integrable (fun y => fderiv ℝ η (x - y) (B y)) μ := by
  have hcont : Continuous (fun y => fderiv ℝ η (x - y) (B y)) :=
    ((hη.continuous_fderiv one_ne_zero).comp (continuous_const.sub continuous_id)).clm_apply hB
  apply hcont.integrable_of_hasCompactSupport
  apply ((hc.fderiv ℝ).comp_homeomorph (Homeomorph.subLeft x)).mono
  exact fun y => mt fun hy : fderiv ℝ η (x - y) = 0 => by simp [hy]

/-- Smoothing a weak transport term uses both the derivative of the test
kernel and the weak divergence of the drift. -/
def smoothedTransport (B : E → E) (d η q : E → ℝ) (x : E) : ℝ :=
  ∫ y, q y * (fderiv ℝ η (x - y) (B y) - η (x - y) * d y) ∂μ

/-- The actual difference between transporting the convolution and
convolving the weak transport term. -/
def transportCommutator (B : E → E) (d η q : E → ℝ) (x : E) : ℝ :=
  fderiv ℝ (q ⋆[lsmul ℝ ℝ, μ] η) x (B x) - smoothedTransport (μ := μ) B d η q x

omit [FiniteDimensional ℝ E] [μ.IsAddHaarMeasure] in
private theorem integrable_weighted_derivative {B : E → E} {η q : E → ℝ}
    (hB : Continuous B) (hη : ContDiff ℝ 1 η) (hc : HasCompactSupport η)
    (hq : LocallyIntegrable q μ) (x : E) :
    Integrable (fun y => q y * fderiv ℝ η (x - y) (B y)) μ := by
  have hcont : Continuous (fun y => fderiv ℝ η (x - y) (B y)) :=
    ((hη.continuous_fderiv one_ne_zero).comp (continuous_const.sub continuous_id)).clm_apply hB
  have hcomp : HasCompactSupport (fun y => fderiv ℝ η (x - y) (B y)) := by
    apply ((hc.fderiv ℝ).comp_homeomorph (Homeomorph.subLeft x)).mono
    exact fun y => mt fun hy : fderiv ℝ η (x - y) = 0 => by simp [hy]
  simpa only [smul_eq_mul, mul_comm] using
    hq.integrable_smul_left_of_hasCompactSupport hcont hcomp

/-- The kernel formula is an identity for the convolution derivative;
there is no differentiability hypothesis on the transported scalar. -/
theorem transportCommutator_eq_integral {B : E → E} {d η q : E → ℝ}
    (hB : Continuous B) (hη : ContDiff ℝ 1 η) (hc : HasCompactSupport η)
    (hq : LocallyIntegrable q μ) (hqd : LocallyIntegrable (fun y => q y * d y) μ)
    (x : E) :
    transportCommutator (μ := μ) B d η q x =
      ∫ y, transportKernel B d η x y * q y ∂μ := by
  have hder := (hc.hasFDerivAt_convolution_right (lsmul ℝ ℝ) hq hη x).fderiv
  have heval := convolution_precompR_apply (lsmul ℝ ℝ) hq (hc.fderiv ℝ)
    (hη.continuous_fderiv one_ne_zero) x (B x)
  have hic := integrable_weighted_derivative (μ := μ) continuous_const hη hc hq x
    (B := fun _ => B x)
  have hib := integrable_weighted_derivative (μ := μ) hB hη hc hq x
  have hid : Integrable (fun y => q y * (η (x - y) * d y)) μ := by
    have hi := hqd.integrable_smul_left_of_hasCompactSupport
      (hη.continuous.comp (continuous_const.sub continuous_id))
      (hc.comp_homeomorph (Homeomorph.subLeft x))
    simpa only [smul_eq_mul, mul_left_comm, mul_comm, mul_assoc,
      Function.comp_apply, Pi.sub_apply, id_eq] using! hi
  unfold transportCommutator smoothedTransport
  rw [hder, heval, convolution_def]
  simp only [lsmul_apply, smul_eq_mul]
  have hi1 := integral_sub hib hid
  have hi2 := integral_add (hic.sub hib) hid
  simp only [Pi.sub_apply] at hi1 hi2
  simp_rw [mul_sub]
  rw [hi1]
  calc
    _ = ∫ y, (q y * fderiv ℝ η (x - y) (B x) -
        q y * fderiv ℝ η (x - y) (B y)) + q y * (η (x - y) * d y) ∂μ := by
      rw [hi2, integral_sub hic hib]
      ring
    _ = _ := by
      apply integral_congr_ae
      filter_upwards with y
      simp only [transportKernel, map_sub]
      ring

omit [FiniteDimensional ℝ E] [μ.IsAddHaarMeasure] in
/-- Local integrability suffices for the kernel pairing. The product with
the weak divergence is retained explicitly. -/
theorem integrable_transportKernel_mul {B : E → E} {d η q : E → ℝ}
    (hB : Continuous B) (hη : ContDiff ℝ 1 η) (hc : HasCompactSupport η)
    (hq : LocallyIntegrable q μ) (hqd : LocallyIntegrable (fun y => q y * d y) μ)
    (x : E) : Integrable (fun y => transportKernel B d η x y * q y) μ := by
  have hic := integrable_weighted_derivative (μ := μ) continuous_const hη hc hq x
    (B := fun _ => B x)
  have hib := integrable_weighted_derivative (μ := μ) hB hη hc hq x
  have hid := hqd.integrable_smul_left_of_hasCompactSupport
    (hη.continuous.comp (continuous_const.sub continuous_id))
    (hc.comp_homeomorph (Homeomorph.subLeft x))
  apply ((hic.sub hib).add hid).congr
  filter_upwards with y
  simp only [Pi.sub_apply, Pi.add_apply, Function.comp_apply, id_eq,
    smul_eq_mul, transportKernel, map_sub]
  ring

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The drift cannot enlarge the support of the smoothing kernel. -/
theorem support_transportKernel_subset {B : E → E} {d η : E → ℝ} {r : ℝ}
    (hs : tsupport η ⊆ Metric.closedBall (0 : E) r) (x : E) :
    Function.support (transportKernel B d η x) ⊆ Metric.closedBall x r := by
  intro y hy
  by_contra hout
  have hz : x - y ∉ tsupport η := by
    intro hz
    apply hout
    simpa only [Metric.mem_closedBall, dist_zero_right, dist_eq_norm,
      norm_sub_rev, sub_zero] using hs hz
  have hη0 := image_eq_zero_of_notMem_tsupport hz
  have hD0 := fderiv_of_notMem_tsupport (𝕜 := ℝ) hz
  exact hy (by simp [transportKernel, hη0, hD0])

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- A Lipschitz drift pays the inverse scale of the kernel derivative.
Only the dimensionless amplitude and weighted derivative bounds remain. -/
theorem transportKernel_bound {B : E → E} {d η : E → ℝ} {L D A M : ℝ}
    (hL : 0 ≤ L) (hD : 0 ≤ D)
    (hB : ∀ x y, ‖B x - B y‖ ≤ L * ‖x - y‖)
    (hd : ∀ y, |d y| ≤ D)
    (hη : ∀ z, |η z| ≤ A / M)
    (hη' : ∀ z, ‖fderiv ℝ η z‖ * ‖z‖ ≤ A / M) (x y : E) :
    |transportKernel B d η x y| ≤ A * (L + D) / M := by
  calc
    _ ≤ |fderiv ℝ η (x - y) (B x - B y)| + |η (x - y) * d y| := abs_add_le _ _
    _ ≤ ‖fderiv ℝ η (x - y)‖ * (L * ‖x - y‖) + |η (x - y)| * D := by
      apply add_le_add
      · have hop : |fderiv ℝ η (x - y) (B x - B y)| ≤
            ‖fderiv ℝ η (x - y)‖ * ‖B x - B y‖ := by
          simpa only [Real.norm_eq_abs] using (fderiv ℝ η (x - y)).le_opNorm (B x - B y)
        exact hop.trans (mul_le_mul_of_nonneg_left (hB x y) (norm_nonneg _))
      · rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (hd y) (abs_nonneg _)
    _ = L * (‖fderiv ℝ η (x - y)‖ * ‖x - y‖) + D * |η (x - y)| := by ring
    _ ≤ L * (A / M) + D * (A / M) :=
      add_le_add (mul_le_mul_of_nonneg_left (hη' _) hL)
        (mul_le_mul_of_nonneg_left (hη _) hD)
    _ = _ := by ring

/-- Weak integration by parts makes the actual transport kernel annihilate
constants. No divergence-free assumption occurs. -/
theorem transportKernel_integral_zero {B : E → E} {d η : E → ℝ}
    (hB : Continuous B) (hd : LocallyIntegrable d μ)
    (hdiv : HasWeakDivergence B d μ)
    (hη : ContDiff ℝ 1 η) (hc : HasCompactSupport η) (x : E) :
    (∫ y, transportKernel B d η x y ∂μ) = 0 := by
  let ψ : E → ℝ := fun y => η (x - y)
  have hψ : ContDiff ℝ 1 ψ := hη.comp (contDiff_const.sub contDiff_id)
  have hcψ : HasCompactSupport ψ := hc.comp_homeomorph (Homeomorph.subLeft x)
  have hid : Integrable (fun y => η (x - y) * d y) μ := by
    simpa only [smul_eq_mul] using
      hd.integrable_smul_left_of_hasCompactSupport hψ.continuous hcψ
  have hib := integrable_derivative_drift (μ := μ) hB hη hc x
  have hic := integrable_derivative_drift (μ := μ) (B := fun _ => B x)
    continuous_const hη hc x
  have hweak := hdiv ψ hψ hcψ
  simp only [ψ, pulled_fderiv hη] at hweak
  have hadd := integral_add hib.neg hid
  simp only [Pi.neg_apply] at hadd
  rw [hadd, integral_neg] at hweak
  have hconst : (∫ y, fderiv ℝ η (x - y) (B x) ∂μ) = 0 := by
    have hz := integral_directional_derivative_zero (μ := μ) hψ hcψ (B x)
    simp only [ψ, pulled_fderiv hη, integral_neg] at hz
    exact neg_eq_zero.mp hz
  simp only [transportKernel, map_sub]
  have hadd' := integral_add (hic.sub hib) hid
  simp only [Pi.sub_apply] at hadd'
  rw [hadd', integral_sub hic hib, hconst]
  linarith

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [BorelSpace E] [μ.IsAddHaarMeasure] in
/-- A cancellation kernel acts only on scalar oscillation. -/
theorem integral_mul_eq_oscillation {k q : E → ℝ} {c : ℝ}
    (hk : Integrable k μ) (hkq : Integrable (fun y => k y * q y) μ)
    (hzero : (∫ y, k y ∂μ) = 0) :
    (∫ y, k y * q y ∂μ) = ∫ y, k y * (q y - c) ∂μ := by
  simp_rw [mul_sub]
  rw [integral_sub hkq (hk.mul_const c), integral_mul_const, hzero, zero_mul, sub_zero]

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [BorelSpace E] [μ.IsAddHaarMeasure] in
/-- A compact cancellation kernel is controlled by the local average
oscillation of the observed scalar. -/
theorem integral_mul_le_average {k q : E → ℝ} {s : Set E} {c C : ℝ}
    (hfin : μ s ≠ ⊤)
    (hq : IntegrableOn q s μ) (hk : Integrable k μ)
    (hkq : Integrable (fun y => k y * q y) μ)
    (hzero : (∫ y, k y ∂μ) = 0)
    (hsupp : Function.support k ⊆ s)
    (hbound : ∀ y, |k y| ≤ C / μ.real s) :
    |∫ y, k y * q y ∂μ| ≤ C * ⨍ y in s, |q y - c| ∂μ := by
  rw [integral_mul_eq_oscillation hk hkq hzero (c := c)]
  have hosc : IntegrableOn (fun y => |q y - c|) s μ := by
    simpa only [Real.norm_eq_abs, Pi.sub_apply] using!
      (hq.sub (integrableOn_const hfin)).norm
  have hout : ∀ y, y ∉ s → |k y * (q y - c)| = 0 := by
    intro y hy
    have hk0 : k y = 0 := by
      by_contra hn
      exact hy (hsupp hn)
    simp [hk0]
  calc
    _ ≤ ∫ y, |k y * (q y - c)| ∂μ := by
      simpa only [Real.norm_eq_abs] using
        (norm_integral_le_integral_norm (fun y => k y * (q y - c)))
    _ = ∫ y in s, |k y * (q y - c)| ∂μ :=
      (setIntegral_eq_integral_of_forall_compl_eq_zero hout).symm
    _ ≤ ∫ y in s, (C / μ.real s) * |q y - c| ∂μ := by
      apply integral_mono_of_nonneg (Eventually.of_forall (fun _ => abs_nonneg _))
        (hosc.const_mul _) (Eventually.of_forall (fun y => ?_))
      dsimp
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_right (hbound y) (abs_nonneg _)
    _ = _ := by
      rw [integral_const_mul, setAverage_eq]
      simp only [smul_eq_mul]
      ring

/-- Cancellation and concentration imply convergence at almost every
Lebesgue point. The observed scalar is only locally integrable. -/
theorem ae_tendsto_integral_cancellation {ι : Type*} {l : Filter ι}
    {k : ι → E → E → ℝ} {r : ι → ℝ} {q : E → ℝ} {C : ℝ}
    (hq : LocallyIntegrable q μ) (hr : Tendsto r l (𝓝[>] 0))
    (hk : ∀ i x, Integrable (k i x) μ)
    (hkq : ∀ i x, Integrable (fun y => k i x y * q y) μ)
    (hzero : ∀ i x, (∫ y, k i x y ∂μ) = 0)
    (hsupp : ∀ i x, Function.support (k i x) ⊆ Metric.closedBall x (r i))
    (hbound : ∀ i x y, |k i x y| ≤ C / μ.real (Metric.closedBall x (r i))) :
    ∀ᵐ x ∂μ, Tendsto (fun i => ∫ y, k i x y * q y ∂μ) l (𝓝 0) := by
  filter_upwards [(Besicovitch.vitaliFamily μ).ae_tendsto_average_norm_sub hq] with x hx
  have havg := (hx.comp (Besicovitch.tendsto_filterAt μ x)).comp hr
  have hlim : Tendsto (fun i => C * ⨍ y in Metric.closedBall x (r i), |q y - q x| ∂μ)
      l (𝓝 0) := by
    simpa only [Real.norm_eq_abs, mul_zero, Function.comp_apply] using! havg.const_mul C
  apply squeeze_zero_norm' ?_ hlim
  filter_upwards with i
  simpa only [Real.norm_eq_abs] using integral_mul_le_average
    (isCompact_closedBall x (r i)).measure_lt_top.ne
    (hq.integrableOn_isCompact (isCompact_closedBall x (r i)))
    (hk i x) (hkq i x) (hzero i x) (hsupp i x) (hbound i x) (c := q x)

end Mettapedia.FluidDynamics.NavierStokes.CIVTransportCommutator
