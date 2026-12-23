import Mettapedia.QuantumTheory.YangMills.WilsonCurvatureChart
import Mettapedia.QuantumTheory.YangMills.WilsonCycleResponse

/-!
# Gauge null directions of an SU(2) local Hessian

Gauge invariance makes the entire orbit of the identity stationary.
Differentiating that zero gradient along the orbit proves the mixed
Hessian identity. No formula for a second derivative of logarithm is
needed. The edge weights can differ across the patch.
-/

noncomputable section
set_option autoImplicit false
open scoped Quaternion ContDiff
open Filter Topology

namespace Mettapedia.QuantumTheory.YangMills.WilsonGaugeHessian

open SU2WilsonBlockPilot SU2WilsonCoordinates WilsonCurvatureChart
open WilsonCycleResponse (pullback first_cycle_jet_zero hasFDerivAt_groupMap hasFDerivAt_logChart_one)

variable {α V : Type*} {s d : α → V} {G : (α → SU2) → ℝ}

def Invariant (s d : α → V) (G : (α → SU2) → ℝ) : Prop :=
  ∀ (g : V → SU2) U, G (fun a => g (s a) * U a * (g (d a))⁻¹) = G U

theorem Invariant.conjugate (h : Invariant s d G) (g : SU2) (U : α → SU2) :
    G (fun a => g * U a * g⁻¹) = G U :=
  h (fun _ => g) U

variable [Fintype α] {w : α → ℝ}

/-- Stationarity in any weighted exponential chart at any pure gauge
field represented in the chart. -/
theorem Invariant.stationary (h : Invariant s d G)
    (hf : DifferentiableAt ℝ (pullback G 1) 0)
    (g : V → SU2) (X : α → Vector)
    (hX : ∀ a, angle w X a = g (s a) * (g (d a))⁻¹) :
    fderiv ℝ (G ∘ angle w) X = 0 := by
  let U (Y : α → Vector) (a : α) := (g (s a))⁻¹ * angle w Y a * g (d a)
  have he : G ∘ angle w = (fun Y => G (U Y)) := by
    funext Y
    simpa only [Function.comp_apply,U,Pi.inv_apply,inv_inv] using (h g⁻¹ (angle w Y)).symm
  have hx : U X = 1 := by funext a; simp [U,hX]
  have hd (a : α) : DifferentiableAt ℝ (fun Y => quaternion (U Y a)) X := by
    have hh := (jet_exp (letter w a) le_rfl).1.differentiable (by simp) X
    simp only [U,quaternion_mul]
    exact (hh.const_mul _).mul_const _
  have hh := hasFDerivAt_groupMap G U X _ (fun a => (hd a).hasFDerivAt) (by rwa [hx])
  rw [he,hh.fderiv,hx,first_cycle_jet_zero G h.conjugate hf]
  simp

theorem Invariant.at_origin (h : Invariant s d G)
    (hf : DifferentiableAt ℝ (pullback G 1) 0) (w : α → ℝ) :
    fderiv ℝ (G ∘ angle w) 0 = 0 :=
  h.stationary hf 1 0 (by simp)

theorem pullback_regular (hw : ∀ a, w a ≠ 0)
    (hf : ContDiff ℝ 2 (G ∘ angle w)) :
    DifferentiableAt ℝ (pullback G 1) 0 := by
  let T := ContinuousLinearMap.pi (letter (fun a => (w a)⁻¹))
  have he : pullback G 1 = G ∘ angle w ∘ T := by
    funext X
    simp only [pullback,Pi.one_apply,mul_one,Function.comp_apply]
    congr 1
    funext a
    change expChart (X a) = expChart (w a • (w a)⁻¹ • X a)
    rw [smul_inv_smul₀ (hw a)]
  rw [he]
  exact ((hf.comp T.contDiff).differentiable (by decide)) _


def scaledGradient (s d : α → V) (w : α → ℝ) (φ : V → Vector) (a : α) : Vector :=
  (w a)⁻¹ • (φ (s a) - φ (d a))

open ContinuousLinearMap (toSpanSingleton)

theorem Invariant.null (h : Invariant s d G) (hw : ∀ a, w a ≠ 0)
    (hf : ContDiff ℝ 2 (G ∘ angle w)) (φ : V → Vector) :
    fderiv ℝ (fderiv ℝ (G ∘ angle w)) 0 (scaledGradient s d w φ) = 0 := by
  let L (v : V) := toSpanSingleton ℝ (φ v)
  let g (t : ℝ) (v : V) := expChart (L v t)
  let U (a : α) (t : ℝ) := g t (s a) * (g t (d a))⁻¹
  let X (t : ℝ) (a : α) := (w a)⁻¹ • logChart (U a t)
  have hg (v : V) : g 0 v = 1 := by simp [g]
  have hu (a : α) : U a 0 = 1 := by simp [U,hg]
  have hx : X 0 = 0 := by funext a; simp [X,hu]
  have hd (a : α) : HasFDerivAt (fun t => quaternion (U a t))
      (imaginaryL.comp (L (s a) + -(L (d a)))) 0 :=
    mul_deriv (exp_deriv (L (s a))) (inv_deriv (exp_deriv (L (d a))))
      (hg _) (by simp [hg,g])
  have ha (a : α) := hasFDerivAt_logChart_one (U a) _ 0 (hu a) (hd a)
  have ht : HasFDerivAt X (toSpanSingleton ℝ (scaledGradient s d w φ)) 0 := by
    apply hasFDerivAt_pi''
    intro a
    convert! (ha a).const_smul ((w a)⁻¹) using 1
    apply ContinuousLinearMap.ext
    intro t
    change t • ((w a)⁻¹ • (φ (s a) - φ (d a))) =
      (w a)⁻¹ • (t • φ (s a) + -(t • φ (d a)))
    rw [smul_comm t,smul_sub,sub_eq_add_neg]
  have hz : (fderiv ℝ (G ∘ angle w) ∘ X) =ᶠ[𝓝 0] 0 := by
    have hgood (a : α) : ∀ᶠ t in 𝓝 0, -1 < SU2WilsonBlockIntegration.Thermal.scalar (U a t) := by
      have hs := (Quaternion.continuous_re.tendsto _).comp (hd a).continuousAt.tendsto
      have hv : Tendsto (fun t => SU2WilsonBlockIntegration.Thermal.scalar (U a t))
          (𝓝 0) (𝓝 1) := by
        simpa only [Function.comp_def,hu,quaternion_one,Quaternion.re_one,
          scalar_eq_quaternion_re] using hs
      exact hv.eventually (eventually_gt_nhds (by norm_num))
    filter_upwards [eventually_all.mpr hgood] with t ht
    apply h.stationary (pullback_regular hw hf) (g t) (X t)
    intro a
    rw [angle,show X t a = (w a)⁻¹ • logChart (U a t) from rfl,smul_inv_smul₀ (hw a),expChart_logChart _ (ht a)]
  have he := ((hf.fderiv_right (m := 1) le_rfl).differentiable (by decide)
    (X 0)).hasFDerivAt.comp 0 ht
  have hh := he.unique ((hasFDerivAt_const (𝕜 := ℝ) (0 : (α → Vector) →L[ℝ] ℝ) (0 : ℝ)).congr_of_eventuallyEq hz)
  have hv := congrArg (fun T : ℝ →L[ℝ] ((α → Vector) →L[ℝ] ℝ) => T 1) hh
  simpa [hx] using hv


open SU2WilsonAveragedHaarFrames (adjointEquiv expChart_adjointEquiv)
open SU2WilsonAveragedKernel (frame frame_quaternion)

theorem vector_conjugate (g u : SU2) :
    vector (g*u*g⁻¹) = adjointEquiv g (vector u) := by
  have he : quaternion u =
      imaginary (vector u) + (quaternion u).re • (1:ℍ) := by
    unfold vector
    rw [imaginary_vectorL]
    apply Quaternion.ext <;> simp
  have ho : frame g g (1:ℍ) = 1 := by rw [← quaternion_one,frame_quaternion]; simp
  change vectorL (quaternion (g*u*g⁻¹)) = vectorL (frame g g (imaginary (vector u)))
  rw [← frame_quaternion,he,map_add,map_smul,ho,map_add,map_smul,
    show vectorL (1:ℍ) = 0 from vectorL_real 1,smul_zero,add_zero]

def colors (α : Type*) [Fintype α] (g : SU2) : (α → Vector) →L[ℝ] (α → Vector) :=
  ContinuousLinearMap.pi fun a => (adjointEquiv g).toContinuousLinearMap.comp
    (ContinuousLinearMap.proj a)

@[simp] theorem colors_apply (g : SU2) (X : α → Vector) (a : α) :
    colors α g X a = adjointEquiv g (X a) := rfl

theorem Invariant.colors_hessian (h : Invariant s d G) (hf : ContDiff ℝ 2 (G ∘ angle w))
    (g : SU2) (X Y : α → Vector) :
    fderiv ℝ (fderiv ℝ (G ∘ angle w)) 0 (colors α g X) (colors α g Y) =
      fderiv ℝ (fderiv ℝ (G ∘ angle w)) 0 X Y := by
  have he : (G ∘ angle w) ∘ colors α g = G ∘ angle w := by
    funext x
    simp only [Function.comp_apply]
    rw [← h.conjugate g (angle w x)]
    congr 1
    funext a
    simp only [angle,colors_apply,← map_smul,expChart_adjointEquiv]
  have hh := (colors α g).iteratedFDeriv_comp_right hf 0 (by simp : (2 : ℕ∞ω) ≤ 2)
  rw [he,map_zero] at hh
  have hv := congrArg (fun T : (α → Vector) [×2]→L[ℝ] ℝ => T ![X,Y]) hh
  rw [ContinuousMultilinearMap.compContinuousLinearMap_apply,iteratedFDeriv_two_apply,
    iteratedFDeriv_two_apply] at hv
  exact hv.symm

end Mettapedia.QuantumTheory.YangMills.WilsonGaugeHessian
