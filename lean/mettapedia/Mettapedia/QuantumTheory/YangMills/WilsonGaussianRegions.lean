/-
Copyright (c) 2026 Oruzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Oruzi
-/
import Mettapedia.ProbabilityTheory.GaussianLocalizedCovariance
import Mettapedia.QuantumTheory.YangMills.SU2WilsonAveragedConditionalLocality

/-!
# Two-region nonlinear marks in the Wilson conditional Gaussian reference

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

end Mettapedia.QuantumTheory.YangMills.WilsonGaussianRegions
