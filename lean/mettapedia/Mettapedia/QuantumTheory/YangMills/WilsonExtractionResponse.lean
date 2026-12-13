import Mettapedia.QuantumTheory.YangMills.SU2WilsonAveragedBlock
import Mettapedia.QuantumTheory.YangMills.WilsonBoundaryResponse
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Signed probes of a generated Wilson interaction

A tag is removed at zero and restored at one. Signed contrasts act on the
*normalized* conditional response. Their adjoints have an exact square
identity, which detects leakage from a region omitted by a local seminorm.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory
namespace Mettapedia.QuantumTheory.YangMills.WilsonExtractionResponse
open WilsonBlockElimination WilsonBoundaryResponse CompactTransferGap

section
variable {X : Type*} [TopologicalSpace X]

def tilt (W F : C(X, ℝ)) (t : ℝ) : C(X, ℝ) :=
  ⟨fun x => W x * Real.exp ((1-t)*F x), by fun_prop⟩

lemma tilt_pos (W F : C(X, ℝ)) (hW : ∀ x, 0 < W x) (t : ℝ) :
    ∀ x, 0 < tilt W F t x := fun x => mul_pos (hW x) (Real.exp_pos _)

@[simp] lemma tilt_one (W F : C(X, ℝ)) : tilt W F 1 = W := by
  ext x
  simp [tilt]

end

section
variable {X Y : Type} [TopologicalSpace X] [CompactSpace X]
  [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
  [TopologicalSpace Y] [CompactSpace Y] [MeasurableSpace Y]
  [BorelSpace Y] [SecondCountableTopology Y]
  (μ : Measure X) (ν : Measure Y) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  (K : WilsonKernelTransport.Kernel (X := X) ν)
  (W : C(X, ℝ)) (hW : ∀ x, 0 < W x)

omit [SecondCountableTopology X] [BorelSpace Y] [IsProbabilityMeasure ν] in
include hW in
theorem tagged_action (F : C(X, ℝ)) (v : Y) (t : ℝ) :
    HasDerivAt (fun r => -Real.log (WilsonKernelTransport.generated μ ν K (tilt W F r) v))
      (WilsonKernelTransport.projectLinear μ ν K (tilt W F t) (tilt_pos W F hW t) F v) t := by
  have : Nonempty X := nonempty_of_isProbabilityMeasure μ
  let w := fun r => (WilsonKernelTransport.joint ν K (tilt W F r)).curry v
  have hw : Continuous (fun z : ℝ × X => w z.1 z.2) := by
    change Continuous (fun z : ℝ × X => W z.2 * Real.exp ((1-z.1)*F z.2) * K.density (v,z.2))
    fun_prop
  have hd (r : ℝ) (x : X) : HasDerivAt (fun u => w u x) (-1 * (w r x * F x)) r := by
    have d := ((((hasDerivAt_const r (1 : ℝ)).sub (hasDerivAt_id' r)).mul_const
      (F x)).exp.const_mul (W x)).mul_const (K.density (v,x))
    convert! d using 1
    change -1 * (W x * Real.exp ((1-r)*F x) * K.density (v,x) * F x) = _
    simp only [Pi.sub_apply]
    ring
  have h := (hasDerivAt_logPartition μ 1 w (fun _ => F) hw
    (F.continuous.comp continuous_snd) hd t
    (fun x => mul_pos (tilt_pos W F hW t x) (K.positive (v,x)))).neg
  rw [neg_mul, one_mul, neg_neg] at h
  exact h

/-- Average a retained observable at fixed input, with the original forward kernel. -/
def forward (G : C(Y, ℝ)) : C(X, ℝ) :=
  ProductMeasure.partialIntegral ν
    (⟨fun p : X × Y => K.density (p.2,p.1) * G p.2, by fun_prop⟩ : C(X × Y, ℝ))

include hW in
theorem adjoint (F : C(X, ℝ)) (G : C(Y, ℝ)) :
    (∫ y, WilsonKernelTransport.generated μ ν K W y *
      WilsonKernelTransport.projectLinear μ ν K W hW F y * G y ∂ν) =
    ∫ x, W x * F x * forward ν K G x ∂μ := by
  let f (p : Y × X) := W p.2 * K.density p * F p.2 * G p.1
  have hi := IntegralKernel.integrable_continuous_fun (ν.prod μ) (show Continuous f by
    unfold f; fun_prop)
  trans ∫ p, f p ∂ν.prod μ
  · rw [integral_prod f hi]
    apply integral_congr_ae
    refine ae_of_all _ fun y => ?_
    let Z := WilsonKernelTransport.generated μ ν K W y
    have hz : Z ≠ 0 := (WilsonKernelTransport.generated_pos μ ν K W hW y).ne'
    change Z * ((∫ x, W x * K.density (y,x) * F x ∂μ) / Z) * G y =
      ∫ x, W x * K.density (y,x) * F x * G y ∂μ
    rw [mul_div_cancel₀ _ hz, integral_mul_const]
  · rw [integral_prod_symm f hi]
    apply integral_congr_ae
    refine ae_of_all _ fun x => ?_
    change (∫ y, W x * K.density (y,x) * F x * G y ∂ν) =
      W x * F x * ∫ y, K.density (y,x) * G y ∂ν
    rw [← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun y => by ring)

/-- A local cutoff on a region of positive Haar mass cannot kill the
conditional response of a forward observable nonzero on that region. -/
theorem detected [Measure.IsOpenPosMeasure μ] (χ : C(X, ℝ)) (G : C(Y, ℝ))
    (hχ : ∀ x, 0 ≤ χ x) (x : X) (hx : 0 < χ x) (h : forward ν K G x ≠ 0) :
    WilsonKernelTransport.projectLinear μ ν K W hW (χ * forward ν K G) ≠ 0 := by
  intro he
  let H := forward ν K G
  have hu := adjoint μ ν K W hW (χ * forward ν K G) G
  rw [he] at hu
  simp only [ContinuousMap.zero_apply,mul_zero,zero_mul,integral_zero] at hu
  have hp : 0 < ∫ y, W y * (χ * H) y * H y ∂μ := by
    have hcont : Continuous (fun y => W y * (χ * H) y * H y) := by fun_prop
    apply integral_pos_of_integrable_nonneg_nonzero (x := x) hcont
      (IntegralKernel.integrable_continuous_fun μ hcont)
    · intro u
      change 0 ≤ W u * (χ u * H u) * H u
      rw [← mul_assoc, mul_assoc, ← sq]
      exact mul_nonneg (mul_nonneg (hW u).le (hχ u)) (sq_nonneg _)
    · exact mul_ne_zero (mul_ne_zero (hW x).ne' (mul_ne_zero hx.ne' h)) h
  exact hp.ne hu

omit [BorelSpace X] [MeasurableSpace X] [SecondCountableTopology Y] in
lemma forward_sum {I : Type} [Fintype I] (G : I → C(Y, ℝ)) (a : I → ℝ) :
    forward ν K (∑ i, a i • G i) = ∑ i, a i • forward ν K (G i) := by
  ext x
  change (∫ y, K.density (y,x) * (∑ i, a i • G i) y ∂ν) = _
  simp only [ContinuousMap.sum_apply,ContinuousMap.smul_apply,smul_eq_mul,Finset.mul_sum]
  rw [integral_finsetSum _ (fun i _ => IntegralKernel.integrable_continuous_fun ν
    (show Continuous (fun y => K.density (y,x) * (a i * G i y)) by fun_prop))]
  apply Finset.sum_congr rfl
  intro i _
  change _ = a i * ∫ y, K.density (y,x) * G i y ∂ν
  rw [← integral_const_mul]
  exact integral_congr_ae (ae_of_all _ fun y => by ring)

/-- An arbitrary finite number of linearly independent forward probes on
the positive part of the cutoff survive the full conditional integration. -/
theorem independent_responses [Measure.IsOpenPosMeasure μ] {I : Type} [Fintype I]
    (χ : C(X, ℝ)) (hχ : ∀ x, 0 ≤ χ x) (G : I → C(Y, ℝ))
    (hG : ∀ a : I → ℝ, (∀ x, 0 < χ x → ∑ i, a i * forward ν K (G i) x = 0) →
      ∀ i, a i = 0) :
    LinearIndependent ℝ (fun i => WilsonKernelTransport.projectLinear μ ν K W hW
      (χ * forward ν K (G i))) := by
  refine Fintype.linearIndependent_iff.mpr fun a ha => hG a ?_
  intro x hx
  by_contra hn
  have he : forward ν K (∑ i, a i • G i) x ≠ 0 := by
    rw [forward_sum]
    simpa only [ContinuousMap.sum_apply,ContinuousMap.smul_apply,smul_eq_mul] using hn
  apply detected μ ν K W hW χ _ hχ x hx he
  rw [forward_sum,Finset.mul_sum,map_sum]
  simpa only [mul_smul_comm,map_smul] using ha

variable {ι : Type} [Fintype ι] (v : ι → Y) (c : ι → ℝ)

/-- Pull the signed evaluation functional back before applying the tag.
Each evaluation has its own generated denominator. -/
def dual : C(X, ℝ) :=
  ⟨fun x => ∑ i, c i * K.density (v i,x) / WilsonKernelTransport.generated μ ν K W (v i),
    by fun_prop⟩

omit [SecondCountableTopology X] [BorelSpace Y] [IsProbabilityMeasure ν] in
include hW in
theorem duality (F : C(X, ℝ)) :
    (∑ i, c i * WilsonKernelTransport.projectLinear μ ν K W hW F (v i)) =
      ∫ x, W x * dual μ ν K W v c x * F x ∂μ := by
  let g (i : ι) (x : X) := c i * (W x * K.density (v i,x) * F x) /
    WilsonKernelTransport.generated μ ν K W (v i)
  have he (x : X) : W x * dual μ ν K W v c x * F x = ∑ i, g i x := by
    simp only [dual, ContinuousMap.coe_mk, Finset.mul_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    unfold g
    ring
  simp_rw [he]
  rw [integral_finsetSum _ (fun i _ => IntegralKernel.integrable_continuous_fun μ
    (show Continuous (g i) by unfold g; fun_prop))]
  apply Finset.sum_congr rfl
  intro i _
  unfold g
  rw [integral_div, integral_const_mul, mul_div_assoc]
  rfl

omit [SecondCountableTopology X] [BorelSpace Y] [IsProbabilityMeasure ν] in
include hW in
theorem positive_contrast [Measure.IsOpenPosMeasure μ] (χ : C(X, ℝ))
    (hχ : ∀ x, 0 ≤ χ x) (x : X) (hx : 0 < χ x) (h : dual μ ν K W v c x ≠ 0) :
    0 < ∑ i, c i * WilsonKernelTransport.projectLinear μ ν K W hW
      (χ * dual μ ν K W v c) (v i) := by
  rw [duality]
  let H := dual μ ν K W v c
  have he (u : X) : W u * H u * (χ * H) u = W u * χ u * H u ^ 2 := by
    simp only [ContinuousMap.mul_apply]; ring
  change 0 < ∫ u, W u * H u * (χ * H) u ∂μ
  simp_rw [he]
  have hc : Continuous (fun u => W u * χ u * H u ^ 2) := by fun_prop
  apply integral_pos_of_integrable_nonneg_nonzero (x := x) hc
    (IntegralKernel.integrable_continuous_fun μ hc)
    (fun u => mul_nonneg (mul_nonneg (hW u).le (hχ u)) (sq_nonneg _))
    (mul_pos (mul_pos (hW x) hx) (sq_pos_of_ne_zero h)).ne'

omit [SecondCountableTopology X] [BorelSpace Y] [IsProbabilityMeasure ν] in
/- The derivative of the finite contrast uses the same tilt in every denominator. -/
include hW in
theorem contrast_deriv (F : C(X, ℝ)) (t : ℝ) :
    HasDerivAt (fun r => ∑ i, c i * -Real.log
        (WilsonKernelTransport.generated μ ν K (tilt W F r) (v i)))
      (∑ i, c i * WilsonKernelTransport.projectLinear μ ν K (tilt W F t)
        (tilt_pos W F hW t) F (v i)) t := by
  exact HasDerivAt.fun_sum (fun i _ => (tagged_action μ ν K W hW F (v i) t).const_mul (c i))

omit [SecondCountableTopology X] [BorelSpace Y] [IsProbabilityMeasure ν] in
/- The same intermediate parameter works for the entire signed probe. -/
include hW in
theorem finite_contrast (F : C(X, ℝ)) :
    ∃ t ∈ Set.Ioo (0:ℝ) 1,
      (∑ i, c i * -Real.log (WilsonKernelTransport.generated μ ν K W (v i))) -
      (∑ i, c i * -Real.log (WilsonKernelTransport.generated μ ν K (tilt W F 0) (v i))) =
        ∫ x, tilt W F t x * dual μ ν K (tilt W F t) v c x * F x ∂μ := by
  have hd := contrast_deriv μ ν K W hW v c F
  obtain ⟨t, ht, he⟩ := exists_hasDerivAt_eq_slope _ _ zero_lt_one
    (continuous_iff_continuousAt.mpr (fun x => (hd x).continuousAt) |>.continuousOn)
    (fun x _ => hd x)
  refine ⟨t, ht, ?_⟩
  rw [← duality μ ν K _ (tilt_pos W F hW t), he]
  simp

end

open SU2WilsonAveragedBlock WilsonDyadicGeometry
/-- Tagging the actual first marginal and differentiating the second integration.
The kernel parameter stays at four times the original inverse coupling. -/
theorem second_wilson_action (n : ℕ) (β : ℝ) (F : C(Field (doubleIndex n), ℝ))
    (v : Field n) (t : ℝ) :
    let W := coupledDensity (doubleIndex n) 4 β
    HasDerivAt (fun r => -Real.log (coarseDensity n (4*β) (tilt W F r) v))
      (SU2WilsonAveragedBlock.project n (4*β) (tilt W F t)
        (tilt_pos W F (coarseDensity_pos _ _ _ (wilsonDensity_pos _ β)) t) F v) t :=
  tagged_action volume volume (kernel n (4*β)) _
    (coarseDensity_pos _ _ _ (wilsonDensity_pos _ β)) F v t

/-- The direct two-layer numerator is the same positive integral as the
staged calculation, with a tilt on the intermediate field. -/
theorem direct_two_layer (n : ℕ) (β : ℝ) (F : C(Field (doubleIndex n), ℝ))
    (v : Field n) (t : ℝ) :
    coarseDensity n (4*β) (tilt (coupledDensity (doubleIndex n) 4 β) F t) v =
    ∫ p : Field (doubleIndex n) × Field (doubleIndex (doubleIndex n)),
      wilsonDensity (doubleIndex n) β p.2 * density (doubleIndex n) (4*β) p *
      Real.exp ((1-t)*F p.1) * density n (4*β) (v,p.1)
        ∂(volume.prod volume) := by
  let f := fun p : Field (doubleIndex n) × Field (doubleIndex (doubleIndex n)) =>
    wilsonDensity (doubleIndex n) β p.2 * density (doubleIndex n) (4*β) p *
      Real.exp ((1-t)*F p.1) * density n (4*β) (v,p.1)
  have hc : Continuous f := by unfold f; fun_prop
  rw [integral_prod f (IntegralKernel.integrable_continuous_fun _ hc)]
  change (∫ u, (coupledDensity (doubleIndex n) 4 β u * Real.exp ((1-t)*F u)) *
    density n (4*β) (v,u)) = _
  apply integral_congr_ae
  refine ae_of_all _ fun u => ?_
  dsimp only [f]
  rw [integral_mul_const, integral_mul_const]
  rfl

/-- Use a single calibration on the two periods. The side index of the
doubled period is `doubleIndex n`, since the actual side is `n+3`. -/
def increment (n : ℕ) (β : ℝ) (F : C(Field (doubleIndex n), ℝ)) (t : ℝ) : ℝ :=
  let wt := tilt (coupledDensity (doubleIndex n) 4 β) F t
  Real.log (coarseDensity n (4*β) wt 1) - Real.log (wt 1)

def incrementScore (n : ℕ) (β : ℝ) (F : C(Field (doubleIndex n), ℝ)) (t : ℝ) : ℝ :=
  F 1 - SU2WilsonAveragedBlock.project n (4*β)
    (tilt (coupledDensity (doubleIndex n) 4 β) F t)
    (tilt_pos _ _ (coarseDensity_pos _ _ _ (wilsonDensity_pos _ β)) t) F 1

theorem increment_deriv (n : ℕ) (β : ℝ) (F : C(Field (doubleIndex n), ℝ)) (t : ℝ) :
    HasDerivAt (increment n β F) (incrementScore n β F t) t := by
  let W := coupledDensity (doubleIndex n) 4 β
  have hw : 0 < W 1 := coarseDensity_pos _ _ _ (wilsonDensity_pos _ β) _
  have he (r : ℝ) : Real.log (tilt W F r 1) = Real.log (W 1) + (1-r)*F 1 := by
    rw [tilt,ContinuousMap.coe_mk,Real.log_mul hw.ne' (Real.exp_pos _).ne',Real.log_exp]
  have h := (second_wilson_action n β F 1 t).neg.sub
    ((((hasDerivAt_const t (1:ℝ)).sub (hasDerivAt_id' t)).mul_const (F 1)).const_add
      (Real.log (W 1)))
  simp only [Pi.sub_apply] at h
  change HasDerivAt (fun r => Real.log (coarseDensity n (4*β) (tilt W F r) 1) -
      Real.log (tilt W F r 1)) _ _
  simp_rw [he]
  unfold incrementScore
  convert! h using 1
  · funext r; simp only [Pi.sub_apply,Pi.neg_apply,neg_neg]; rfl
  · ring

theorem doubled_increment_deriv (n : ℕ) (β : ℝ) (F : C(Field (doubleIndex n), ℝ))
    (G : C(Field (doubleIndex (doubleIndex n)), ℝ)) (t : ℝ) :
    HasDerivAt (fun r => 16 * increment n β F r - increment (doubleIndex n) β G r)
      (16 * incrementScore n β F t - incrementScore (doubleIndex n) β G t) t :=
  ((increment_deriv n β F t).const_mul 16).sub (increment_deriv (doubleIndex n) β G t)

/-- The actual, normalized last-link factor, including zero path means.
The complex continuation in a retained rotation needs a separate bound. -/
theorem real_kernel_activity {n : ℕ} {β : ℝ} (hb : 0 ≤ β) (hs : β ≤ 1/16)
    (u : Field (doubleIndex n)) (v : Field n) (l : StrongCouplingCrossing.Link 4 n) :
    |SU2WilsonAveragedKernel.rho (4*β) (SU2WilsonAveragedPaths.mean u l) (v l) - 1| ≤
      16*β := by
  obtain ⟨hl,hu⟩ := SU2WilsonAveragedKernel.rho_bounds (s := 4*β) (by positivity)
    (SU2WilsonAveragedPaths.norm_mean_le u l) (v l)
  have he := Real.exp_bound_div_one_sub_of_interval (x := 2*(4*β))
    (by positivity) (by linarith)
  have hr : 1 / (1 - 2 * (4*β)) ≤ 1 + 16*β := by
    rw [div_le_iff₀ (by linarith : 0 < 1 - 2*(4*β))]
    nlinarith
  exact abs_le.mpr ⟨by linarith [Real.add_one_le_exp (-2*(4*β))],
    by linarith [hu.trans (he.trans hr)]⟩

end Mettapedia.QuantumTheory.YangMills.WilsonExtractionResponse
