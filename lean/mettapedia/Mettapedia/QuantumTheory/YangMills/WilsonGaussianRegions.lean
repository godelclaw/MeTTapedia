/-
Copyright (c) 2026 Oruzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Oruzi
-/
import Mettapedia.ProbabilityTheory.GaussianLocalizedCovariance
import Mettapedia.ProbabilityTheory.RegionalResolvent
import Mettapedia.QuantumTheory.YangMills.WilsonReferenceInterfaces
import Mettapedia.QuantumTheory.YangMills.SU2WilsonAveragedConditionalLocality

/-!
# Regional bounds for the Wilson conditional Gaussian reference

The generated charged conditional precision at penalty four has upper rate
five and inverse entries bounded by `(2 / gamma) * exp (-eta * distance)`.
Exact Gaussian innovation coupling extends that linear estimate to bounded
nonlinear marks on separated regions. For a left patch of size `m`, the
constant is `4 * sqrt (10 * (m + 1)) / gamma`, fixed before inverse coupling,
volume, depth and every compatible Cartan background. Right coordinate
Lipschitz constants are measured in thermal units `sqrt beta`.

Uniform-norm differentiation yields a spatial estimate for the actual
second parameter derivative of the two-mark covariance under the frozen
reference law. Its three terms have weights one, two and one. If the marks
are twice parameter-differentiable local weights, their second jets need
one spatial Lipschitz bound; no arbitrary-order response is inferred.

Arbitrary principal regions inherit a uniform inverse-row bound. The exact
Gaussian mean induced by bounded exterior coordinates decays exponentially
into the region, uniformly in depth and compatible Cartan background. A
logarithmic collar makes this displacement at most `delta/beta`; the existing
lattice counting theorem bounds its volume by a constant times
`(1 + log beta)^4`. The general regional partition identity retains the
minimum shift. Bounding the exterior coordinates in a nonlinear chart and
paying its regional entropy remain application obligations.

The reference is the normalized charged complex Gaussian with the complete
generated conditional precision. It is not the generated SU(2) Haar law.
Regional Haar activities and their normalizers have not been constructed by
these statements. A changing background or measure must be represented by
its exact density ratio and differentiated inside the marks before these
fixed-law identities can apply. The neutral colour, reconstruction of
connected activities, and the full-Haar lower reserve remain separate.
-/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
open MeasureTheory ProbabilityTheory Finset Matrix
open scoped Classical ComplexOrder BoundedContinuousFunction
namespace Mettapedia.QuantumTheory.YangMills.WilsonGaussianRegions
open SU2WilsonAveragedConditionalLocality SU2WilsonAveragedStiffness
open SU2WilsonAveragedRooted
open Mettapedia.ProbabilityTheory.GaussianLocalizedCovariance
open Mettapedia.ProbabilityTheory.GaussianQuadraticElimination

/-- The patch-size constant is fixed before volume, depth, coupling and background. -/
def regionConstant (m : ℕ) : ℝ:=
  4*Real.sqrt (10*((m:ℝ)+1))/uniformConditionalRate 4

lemma regionConstant_pos (m : ℕ) : 0<regionConstant m:=by
  unfold regionConstant
  exact div_pos (mul_pos (by norm_num) (Real.sqrt_pos.2 (by positivity)))
    (uniformConditionalRate_pos (by norm_num))

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- Nonlinear bounded marks on separated regions of the actual normalized charged
conditional Gaussian reference. This is not a covariance bound for the Haar law. -/
theorem conditionalGaussian_region_covariance (n j : ℕ) {β : ℝ} (hβ : 0<β)
    (b : ℕ→Fin 4→Circle) (hb : ∀k μ,(b (k+1) μ)^2=b k μ)
    (e : (ι⊕κ)≃RootIndex n)
    (f : (ι→ℂ)→ℝ) (g : (κ→ℂ)→ℝ) (hf : Continuous f) (hg : Continuous g)
    {M N : ℝ} (hM : 0≤M) (hfb : ∀x,|f x|≤M) (hgb : ∀y,|g y|≤N)
    (L : κ→ℝ) (hL : ∀k,0≤L k)
    (hlip : ∀y z,|g y-g z|≤Real.sqrt β*(∑k,L k*‖y k-z k‖))
    (D : ℝ) (hsep : ∀k,L k≠0 → ∀i,
      D≤dist (rootOrigin n (e (.inr k))) (rootOrigin n (e (.inl i)))) :
    |covariance (fun z : RootIndex n→ℂ=>f (fun i=>z (e (.inl i))))
      (fun z=>g (fun k=>z (e (.inr k)))) (conditionalGaussianLaw n j β b)|≤
      regionConstant (Fintype.card ι)*M*Real.exp (-conditionalInverseRate*D)*(∑k,L k) :=by
  have hg0 : 0<uniformConditionalRate 4:=uniformConditionalRate_pos (by norm_num)
  have hh:=covariance_thermal_partition (generatedConditional n j 4 b)
    (generatedConditional_posDef (by norm_num) n j b hb) e hβ f g hf hg hM
    (by norm_num : (0:ℝ)<5) hfb hgb L
    (fun _=>(2/uniformConditionalRate 4)*Real.exp (-conditionalInverseRate*D)) hL
    (fun _=>mul_pos (div_pos (by norm_num) hg0) (Real.exp_pos _)) hlip
    (fun z=>by simpa only [show (5:ℝ)*4/4=5 by norm_num] using
      generatedConditional_upper (by norm_num : (0:ℝ)<4) n j b hb z) (by
      intro k hk i
      apply (generatedConditional_inverse_exp_decay n j b hb (e (.inr k)) (e (.inl i))).trans
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply Real.exp_le_exp.mpr
      exact mul_le_mul_of_nonpos_left (hsep k hk i) (neg_nonpos.mpr conditionalInverseRate_pos.le))
  norm_num only [show (2:ℝ)*5=10 by norm_num] at hh
  convert hh using 1 <;> first | rfl | (simp only [←Finset.sum_mul,regionConstant];ring)

/-- A genuine second derivative under the frozen reference law. Every derivative
of a normalized regional mark must include its own local partition factor. -/
theorem conditionalGaussian_region_second (n j : ℕ) {β : ℝ} (hβ : 0<β)
    (b : ℕ→Fin 4→Circle) (hb : ∀k μ,(b (k+1) μ)^2=b k μ)
    (e : (ι⊕κ)≃RootIndex n)
    (f : Fin 3→ℝ→((ι→ℂ) →ᵇ ℝ)) (g : Fin 3→ℝ→((κ→ℂ) →ᵇ ℝ)) (t : ℝ)
    (hf : ∀u,HasDerivAt (f 0) (f 1 u) u) (hg : ∀u,HasDerivAt (g 0) (g 1 u) u)
    (hf₁ : HasDerivAt (f 1) (f 2 t) t) (hg₁ : HasDerivAt (g 1) (g 2 t) t)
    (M N : Fin 3→ℝ) (hM : ∀r,0≤M r)
    (hfb : ∀r x,|f r t x|≤M r) (hgb : ∀r y,|g r t y|≤N r)
    (L : Fin 3→κ→ℝ) (hL : ∀r k,0≤L r k)
    (hlip : ∀r y z,|g r t y-g r t z|≤Real.sqrt β*(∑k,L r k*‖y k-z k‖))
    (D : ℝ) (hsep : ∀r k,L r k≠0 → ∀i,
      D≤dist (rootOrigin n (e (.inr k))) (rootOrigin n (e (.inl i)))) :
    |deriv (deriv (fun u=>covariance
      (fun z : RootIndex n→ℂ=>f 0 u (fun i=>z (e (.inl i))))
      (fun z=>g 0 u (fun k=>z (e (.inr k)))) (conditionalGaussianLaw n j β b))) t|≤
      regionConstant (Fintype.card ι)*Real.exp (-conditionalInverseRate*D)*
        (M 2*(∑k,L 0 k)+2*M 1*(∑k,L 1 k)+M 0*(∑k,L 2 k)) :=by
  let μ:=conditionalGaussianLaw n j β b
  let :=conditionalGaussian_isProbability n j hβ b hb
  let π₁ : C((RootIndex n→ℂ),(ι→ℂ)):=⟨fun z i=>z (e (.inl i)),by fun_prop⟩
  let π₂ : C((RootIndex n→ℂ),(κ→ℂ)):=⟨fun z k=>z (e (.inr k)),by fun_prop⟩
  have hd:=hasDerivAt_deriv_covariance_comp μ π₁ π₂ hf hg hf₁ hg₁
  dsimp only [π₁,π₂,μ,ContinuousMap.coe_mk] at hd
  rw [hd.deriv]
  have h20:=conditionalGaussian_region_covariance n j hβ b hb e (f 2 t) (g 0 t)
    (f 2 t).continuous (g 0 t).continuous (hM 2) (hfb 2) (hgb 0)
    (L 0) (hL 0) (hlip 0) D (hsep 0)
  have h11:=conditionalGaussian_region_covariance n j hβ b hb e (f 1 t) (g 1 t)
    (f 1 t).continuous (g 1 t).continuous (hM 1) (hfb 1) (hgb 1)
    (L 1) (hL 1) (hlip 1) D (hsep 1)
  have h02:=conditionalGaussian_region_covariance n j hβ b hb e (f 0 t) (g 2 t)
    (f 0 t).continuous (g 2 t).continuous (hM 0) (hfb 0) (hgb 2)
    (L 2) (hL 2) (hlip 2) D (hsep 2)
  calc
    _≤(|covariance (fun z=>f 2 t (π₁ z)) (fun z=>g 0 t (π₂ z)) μ|+
      2*|covariance (fun z=>f 1 t (π₁ z)) (fun z=>g 1 t (π₂ z)) μ|)+
      |covariance (fun z=>f 0 t (π₁ z)) (fun z=>g 2 t (π₂ z)) μ|:=by
        apply (abs_add_le _ _).trans
        apply add_le_add _ le_rfl
        simpa only [abs_mul,show |(2:ℝ)|=2 by norm_num,π₁,π₂,μ,ContinuousMap.coe_mk] using abs_add_le
          (covariance (fun z=>f 2 t (π₁ z)) (fun z=>g 0 t (π₂ z)) μ)
          (2*covariance (fun z=>f 1 t (π₁ z)) (fun z=>g 1 t (π₂ z)) μ)
    _≤_:=by dsimp only [π₁,π₂,μ,ContinuousMap.coe_mk] at *;nlinarith only [h20,h11,h02]

namespace Boundary
set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 512
open Mettapedia.ProbabilityTheory
open Mettapedia.QuantumTheory.YangMills SU2WilsonAveragedConditionalLocality
open SU2WilsonAveragedStiffness SU2WilsonAveragedRooted
open SU2WilsonAveragedGaussianAnalytic SU2WilsonAveragedEntropyLocality
open SU2WilsonAveragedResolvent
open StrongCouplingCrossing WilsonDyadicGeometry
open Mettapedia.ProbabilityTheory.LocalizedResolvent

/-- The positive boundary-decay rate is fixed before region, volume, depth and background. -/
def rate : ℝ := min (conditionalInverseRate/2) precisionRowRate
lemma rate_pos : 0<rate := lt_min (half_pos conditionalInverseRate_pos) precisionRowRate_pos
def inverseRowBudget : ℝ :=
  (98/uniformConditionalRate 4)*exponentialVolumeBound 4 (conditionalInverseRate/2)
lemma inverseRowBudget_nonneg : 0 ≤ inverseRowBudget := by
  unfold inverseRowBudget exponentialVolumeBound
  positivity [uniformConditionalRate_pos (by norm_num : (0:ℝ)<4)]
def budget : ℝ := inverseRowBudget*conditionalRowConstant
lemma budget_nonneg : 0≤budget :=
  mul_nonneg inverseRowBudget_nonneg conditionalRowConstant_nonneg

lemma precision_rows (n j : ℕ) (b : ℕ→Fin 4→Circle)
    (hb : ∀k μ,(b (k+1) μ)^2=b k μ) (i : RootIndex n) :
    (∑k,Real.exp (precisionRowRate*dist (rootOrigin n i) (rootOrigin n k))*
      ‖generatedConditional n j 4 b i k‖)≤conditionalRowConstant := by
  let _ : PseudoMetricSpace (RootIndex n):=PseudoMetricSpace.induced (rootOrigin n) inferInstance
  exact conditional_weighted_row n (fun μ=>(b 1 μ:ℂ)) (fun μ=>(b 1 μ).norm_coe) _
    (fun e=>generatedPrecision_weighted_row_le (doubleIndex n) (fun k μ=>b (k+1) μ)
      (fun k μ=>hb (k+1) μ) j e) i

/-- Uniform inverse rows for every principal region of the actual generated
charged conditional precision, at the frozen penalty four. -/
theorem inverse_rows (n j : ℕ) (b : ℕ→Fin 4→Circle)
    (hb : ∀k μ,(b (k+1) μ)^2=b k μ) (S : Finset (RootIndex n)) (i : S) :
    (∑k : S,Real.exp ((conditionalInverseRate/2)*dist (rootOrigin n i.val) (rootOrigin n k.val))*
      ‖((generatedConditional n j 4 b).submatrix Subtype.val Subtype.val : Matrix S S ℂ)⁻¹ i k‖)≤
      inverseRowBudget := by
  let _ : PseudoMetricSpace (RootIndex n):=PseudoMetricSpace.induced (rootOrigin n) inferInstance
  have h := RegionalResolvent.principal_inverse_rows S (generatedConditional n j 4 b)
    (generatedConditional_posDef (by norm_num) n j b hb)
    (uniformConditionalRate_pos (by norm_num)) uniformConditionalRate_lt_six
    precisionRowRate_pos.le conditionalRowConstant_nonneg
    (fun x=>generated_conditional_lower (by norm_num) n j b hb x)
    (fun x=>by
      have hu:=generatedConditional_upper (by norm_num : (0:ℝ)<4) n j b hb x
      have hm : 0≤∑i,‖x i‖^2:=sum_nonneg (fun _ _=>sq_nonneg _)
      norm_num only at hu
      linarith)
    (precision_rows n j b hb)
    (fun i=>root_exp_count (half_pos conditionalInverseRate_pos) n (rootOrigin n i))
  exact (h i).trans_eq (by unfold inverseRowBudget;ring)

/-- Decay of the exact Gaussian regional mean induced by bounded exterior data.
This does not bound an actual Haar conditional mean. -/
theorem response_bound (n j : ℕ) (b : ℕ→Fin 4→Circle)
    (hb : ∀k μ,(b (k+1) μ)^2=b k μ) (S : Finset (RootIndex n))
    (ξ : RootIndex n→ℂ) {B R : ℝ} (hB : 0≤B) (hξ : ∀i,‖ξ i‖≤B)
    (i : S) (hsep : ∀k,k∉S→R≤dist (rootOrigin n i.val) (rootOrigin n k)) :
    ‖RegionalResolvent.boundaryResponse S (generatedConditional n j 4 b) ξ i‖≤
      budget*B*Real.exp (-rate*R) := by
  let _ : PseudoMetricSpace (RootIndex n):=PseudoMetricSpace.induced (rootOrigin n) inferInstance
  apply RegionalResolvent.boundaryResponse_bound S _ rate_pos.le
    conditionalRowConstant_nonneg hB _ _ ξ hξ i hsep
  · intro a
    apply le_trans _ (inverse_rows n j b hb S a)
    apply sum_le_sum
    intro k _
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (min_le_left _ _) dist_nonneg)) (norm_nonneg _)
  · intro a
    apply le_trans _ (precision_rows n j b hb a)
    apply sum_le_sum
    intro k _
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (min_le_right _ _) dist_nonneg)) (norm_nonneg _)

/-- A logarithmic collar makes the exterior mean shift at most `delta/beta`. -/
theorem thermal_response_bound (n j : ℕ) (b : ℕ→Fin 4→Circle)
    (hb : ∀k μ,(b (k+1) μ)^2=b k μ) (S : Finset (RootIndex n))
    (ξ : RootIndex n→ℂ) {B δ β R : ℝ} (hB : 0≤B) (hξ : ∀i,‖ξ i‖≤B)
    (hδ : 0<δ) (hβ : 0<β)
    (hR : RegionalResolvent.thermalBuffer rate (budget*B) δ β≤R)
    (i : S) (hsep : ∀k,k∉S→R≤dist (rootOrigin n i.val) (rootOrigin n k)) :
    ‖RegionalResolvent.boundaryResponse S (generatedConditional n j 4 b) ξ i‖≤δ/β := by
  exact (response_bound n j b hb S ξ hB hξ i hsep).trans
    (RegionalResolvent.thermalBuffer_decay rate_pos
      (mul_nonneg budget_nonneg hB) hδ hβ hR)

/-- The same collar has fourth-power logarithmic volume. This reuses the
existing lattice counting estimate; a per-anchor entropy payment is separate. -/
theorem thermal_halo_card {n : ℕ} {B δ β : ℝ}
    (hB : 0≤B) (hδ : 0<δ) (hβ : 1≤β) (S : Finset (Link 4 n)) :
    ((WilsonReferenceInterfaces.sourceHalo
      (RegionalResolvent.thermalBuffer rate (budget*B) δ β) S).card:ℝ)≤
      WilsonReferenceInterfaces.anchorVolumeBudget*
        (RegionalResolvent.bufferBudget rate (budget*B) δ)^4*
          (1+Real.log β)^4*(S.card:ℝ) := by
  have hG := mul_nonneg budget_nonneg hB
  have hβ0 : 0≤β := by linarith only [hβ]
  have hR := RegionalResolvent.thermalBuffer_nonneg rate_pos hG hδ hβ0
  have h := WilsonReferenceInterfaces.sourceHalo_card_le hR S
  have hp := pow_le_pow_left₀ (by linarith only [hR])
    (RegionalResolvent.thermalBuffer_logarithmic rate_pos hG hδ hβ) 4
  apply h.trans
  have hm := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hp WilsonReferenceInterfaces.anchorVolumeBudget_nonneg)
    (Nat.cast_nonneg S.card)
  simpa only [mul_pow,mul_assoc] using hm

end Boundary

end Mettapedia.QuantumTheory.YangMills.WilsonGaussianRegions
