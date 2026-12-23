import Mathlib.Analysis.InnerProductSpace.Calculus
import Mettapedia.Analysis.ParameterizedTaylor
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Entire coefficients and the response of log moduli

Store the entries of finite matrix symbols in an algebra of entire
functions. Determinants can be taken inside the algebra. Local response
estimates for their logarithms require nonvanishing only at the base
of a perturbation, and are independent of any choice of logarithm branch.
-/

set_option autoImplicit false
noncomputable section

open Complex
open scoped ContDiff
namespace Mettapedia.Analysis.EntireResponse

variable (U : Type*) [NormedAddCommGroup U] [NormedSpace ℂ U]

def algebra : Subalgebra ℂ (U → ℂ) where
  carrier := {f | ContDiff ℂ ∞ f}
  algebraMap_mem' c := by exact (show ContDiff ℂ ∞ (fun _ : U => c) from contDiff_const)
  add_mem' {a b} ha hb := by
    exact (show ContDiff ℂ ∞ a from ha).add (show ContDiff ℂ ∞ b from hb)
  mul_mem' {a b} ha hb := by
    exact (show ContDiff ℂ ∞ a from ha).mul (show ContDiff ℂ ∞ b from hb)
  zero_mem' := by exact (show ContDiff ℂ ∞ (fun _ : U => (0:ℂ)) from contDiff_const)
  one_mem' := by exact (show ContDiff ℂ ∞ (fun _ : U => (1:ℂ)) from contDiff_const)

abbrev Coeff := ↥(algebra U)

variable {U}

def atPoint (u : U) : Coeff U →+* ℂ :=
  (Pi.evalRingHom (fun _ : U => ℂ) u).comp (algebra U).val.toRingHom

def scalar (r : ℝ) : Coeff U := algebraMap ℂ _ (r : ℂ)

@[simp] lemma atPoint_scalar (u : U) (r : ℝ) : atPoint u (scalar r) = r := rfl

theorem smooth (f : Coeff U) : ContDiff ℂ ∞ (fun z => atPoint z f) := f.property

def lift (f : ℂ → ℂ) (h : Differentiable ℂ f) (g : Coeff U) : Coeff U :=
  ⟨fun z => f (atPoint z g), h.contDiff.comp (smooth g)⟩

@[simp] lemma atPoint_lift (u : U) (f : ℂ → ℂ) (h : Differentiable ℂ f) (g : Coeff U) :
    atPoint u (lift f h g) = f (atPoint u g) := rfl

def slope (f : ℂ → ℂ) (h : Differentiable ℂ f) :=
  lift (U := U) (dslope f 0) (differentiableOn_univ.mp
    ((Complex.differentiableOn_dslope Filter.univ_mem).mpr h.differentiableOn))

lemma slope_mul (f : ℂ → ℂ) (h : Differentiable ℂ f) (g : Coeff U) (u : U) :
    atPoint u g * atPoint u (slope f h g) = f (atPoint u g) - f 0 := by
  simpa only [slope, atPoint_lift, sub_zero, smul_eq_mul] using
    sub_smul_dslope f 0 (atPoint u g)

lemma slope_zero {f : ℂ → ℂ} (h : Differentiable ℂ f) {g : Coeff U} {u : U}
    (hu : atPoint u g = 0) : atPoint u (slope f h g) = deriv f 0 := by
  rw [slope, atPoint_lift, hu, dslope_same]

def exponential (g : Coeff U) := lift Complex.exp Complex.differentiable_exp g

def cosine (g : Coeff U) := lift Complex.cos Complex.differentiable_cos g

def sinc (g : Coeff U) := slope Complex.sin Complex.differentiable_sin g

def exprel (g : Coeff U) := slope Complex.exp Complex.differentiable_exp g

@[simp] lemma atPoint_exponential (g : Coeff U) (u : U) :
    atPoint u (exponential g) = Complex.exp (atPoint u g) := rfl

@[simp] lemma atPoint_cosine (g : Coeff U) (u : U) :
    atPoint u (cosine g) = Complex.cos (atPoint u g) := rfl

lemma sinc_zero {g : Coeff U} {u : U} (h : atPoint u g = 0) :
    atPoint u (sinc g) = 1 := by
  rw [sinc, slope_zero _ h, (Complex.hasDerivAt_sin 0).deriv, Complex.cos_zero]

lemma exprel_zero {g : Coeff U} {u : U} (h : atPoint u g = 0) :
    atPoint u (exprel g) = 1 := by
  rw [exprel, slope_zero _ h, (Complex.hasDerivAt_exp 0).deriv, Complex.exp_zero]

theorem sinc_eq (g : Coeff U) (u : U) :
    atPoint u g * atPoint u (sinc g) = Complex.sin (atPoint u g) := by
  simpa [sinc] using slope_mul Complex.sin Complex.differentiable_sin g u

theorem exprel_eq (g : Coeff U) (u : U) :
    atPoint u g * atPoint u (exprel g) = Complex.exp (atPoint u g) - 1 := by
  simpa [exprel] using slope_mul Complex.exp Complex.differentiable_exp g u

open Filter Topology
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

def price (g : Coeff U) (x : U) := Real.log ‖atPoint x g‖

theorem smooth_price (g : Coeff U) {X : V → U} {v : V}
    (hX : ContDiffAt ℝ 5 X v) (hg : atPoint (X v) g ≠ 0) :
    ContDiffAt ℝ 5 (fun y => price g (X y)) v := by
  have hc := ((smooth g).restrict_scalars ℝ).contDiffAt (x := X v)
  have he := (hc.of_le (by simp : (5:ℕ∞ω) ≤ ∞)).comp v hX
  exact (he.norm ℂ hg).log (norm_ne_zero_iff.mpr hg)

lemma normalized_log {f : ℂ → ℂ} (h : AnalyticAt ℂ f 0) (hn : f 0 ≠ 0) :
    ∃ g : ℂ → ℂ, AnalyticAt ℂ g 0 ∧
      ∀ᶠ z in nhds (0:ℂ), (g z).re = Real.log ‖f z‖ := by
  let g := fun z => Complex.log (f z / f 0) + (Real.log ‖f 0‖ : ℂ)
  have hs : f 0 / f 0 ∈ slitPlane := by rw [div_self hn]; exact one_mem_slitPlane
  refine ⟨g, ((h.div analyticAt_const hn).clog hs).add analyticAt_const, ?_⟩
  filter_upwards [h.continuousAt.eventually (eventually_ne_nhds hn)] with z hz
  simp [g, log_re, Real.log_div (norm_ne_zero_iff.mpr hz) (norm_ne_zero_iff.mpr hn)]

theorem fourth_rotation {f : ℂ → ℂ} (h : AnalyticAt ℂ f 0) (hn : f 0 ≠ 0) :
    iteratedDeriv 4 (fun t : ℝ => Real.log ‖f (-I*t)‖) 0 =
      iteratedDeriv 4 (fun t : ℝ => Real.log ‖f t‖) 0 := by
  obtain ⟨g,hg,he⟩ := normalized_log h hn
  have hu (u : ℂ) : iteratedDeriv 4 (fun t : ℝ => Real.log ‖f (u*t)‖) 0 =
      (iteratedDeriv 4 g 0 * u^4).re := by
    have hc : Continuous (fun t : ℝ => u * t) := by fun_prop
    have hm : Filter.Tendsto (fun t : ℝ => u*t) (nhds 0) (nhds 0) :=
      by simpa using hc.tendsto 0
    have he' : (fun t : ℝ => (g (u*t)).re) =ᶠ[nhds 0]
        fun t : ℝ => Real.log ‖f (u*t)‖ := hm.eventually he
    rw [← he'.iteratedDeriv_eq]
    simpa using real_ray (f := g) 4 u (x := 0) (by simpa)
  rw [hu, show (-I)^4 = 1 by rw [Even.neg_pow (by decide : Even 4), I_pow_four]]
  simpa using (hu 1).symm


variable (A B : Coeff (U × ℂ))

/-- The factor one half applies to the bordered determinant only. -/
def ratio (x : U) (t : ℂ) :=
  (1/2 : ℝ) * price A (x,t) - price B (x,t)

theorem ratio_rotation {x : U} (ha : atPoint (x,0) A ≠ 0) (hb : atPoint (x,0) B ≠ 0) :
    iteratedDeriv 4 (fun t : ℝ => ratio A B x (-I*t)) 0 =
      iteratedDeriv 4 (fun t : ℝ => ratio A B x t) 0 := by
  have hc (g : Coeff (U × ℂ)) : AnalyticAt ℂ (fun z => atPoint (x,z) g) 0 := by
    have hu : ContDiff ℂ ∞ (fun z : ℂ => (x,z)) := by fun_prop
    exact (((smooth g).comp hu).differentiable (by simp)).analyticAt 0
  obtain ⟨f,hf,ef⟩ := normalized_log (hc A) ha
  obtain ⟨g,hg,eg⟩ := normalized_log (hc B) hb
  let L := fun z => ((1/2 : ℝ) : ℂ) * f z - g z
  have hl : AnalyticAt ℂ L 0 := (analyticAt_const.mul hf).sub hg
  have he (u : ℂ) : iteratedDeriv 4 (fun t : ℝ => ratio A B x (u*t)) 0 =
      (iteratedDeriv 4 L 0 * u^4).re := by
    have hm : Tendsto (fun t : ℝ => u*t) (𝓝 0) (𝓝 0) := by
      simpa using (show Continuous (fun t : ℝ => u*t) by fun_prop).tendsto 0
    have hp : (fun t : ℝ => (L (u*t)).re) =ᶠ[𝓝 0] fun t : ℝ => ratio A B x (u*t) := by
      filter_upwards [hm.eventually ef, hm.eventually eg] with t hf hg
      simp only [L, Complex.sub_re, Complex.mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero, hf, hg, ratio, price]
    rw [← hp.iteratedDeriv_eq]
    simpa using real_ray (f := L) 4 u (x := 0) (by simpa)
  rw [he, show (-I)^4 = 1 by rw [Even.neg_pow (by decide : Even 4), I_pow_four]]
  simpa using (he 1).symm

theorem smooth_ratio {X : V → U} {v : V}
    (hX : ContDiffAt ℝ 5 X v) (ha : atPoint (X v,0) A ≠ 0) (hb : atPoint (X v,0) B ≠ 0) :
    ContDiffAt ℝ 1 (fourthResponse (fun y t => ratio A B (X y) (-I*t))) v := by
  let J := fun z : V × ℝ => (X z.1, -I*z.2)
  have hj : ContDiffAt ℝ 5 J (v,0) := by
    exact (hX.comp (v,0) contDiffAt_fst).prodMk (contDiffAt_const.mul
      (Complex.ofRealCLM.contDiff.contDiffAt.comp (v,0) contDiffAt_snd))
  have hv : J (v,0) = (X v,0) := by simp [J]
  apply smooth_fourth
  exact (contDiffAt_const.mul (smooth_price A (X := J) hj (by rwa [hv]))).sub
    (smooth_price B (X := J) hj (by rwa [hv]))

end Mettapedia.Analysis.EntireResponse
