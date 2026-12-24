import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Tactic.LinearCombination

/-!
# Comparing a complex radial equation with its real part

For a nonnegative weight vanishing at the origin we compare the regular
solution of (p f')' = p z f to a positive solution for the real part of z.
The imaginary part of the potential may vary with the radius.
-/

set_option autoImplicit false
noncomputable section

open Set Complex

namespace Mettapedia.Analysis.RadialComparison

private def dot (a b : ℂ) : ℝ := a.re * b.re + a.im * b.im

private lemma dot_deriv {x : ℝ} {a b : ℝ → ℂ} {a' b' : ℂ}
    (ha : HasDerivAt a a' x) (hb : HasDerivAt b b' x) :
    HasDerivAt (fun t ↦ dot (a t) (b t))
      (dot a' (b x) + dot (a x) b') x := by
  have ha₁ : HasDerivAt (fun t ↦ (a t).re) a'.re x :=
    reCLM.hasFDerivAt.comp_hasDerivAt x ha
  have ha₂ : HasDerivAt (fun t ↦ (a t).im) a'.im x :=
    imCLM.hasFDerivAt.comp_hasDerivAt x ha
  have hb₁ : HasDerivAt (fun t ↦ (b t).re) b'.re x :=
    reCLM.hasFDerivAt.comp_hasDerivAt x hb
  have hb₂ : HasDerivAt (fun t ↦ (b t).im) b'.im x :=
    imCLM.hasFDerivAt.comp_hasDerivAt x hb
  convert! (ha₁.mul hb₁).add (ha₂.mul hb₂) using 1
  unfold dot
  ring

private theorem inc {f : ℝ → ℝ} (hf : Continuous f)
    (hd : ∀ t : ℝ, 0 < t → 0 ≤ deriv f t)
    (hh : ∀ t : ℝ, DifferentiableAt ℝ f t) :
    MonotoneOn f (Ici 0) := by
  refine monotoneOn_of_deriv_nonneg (convex_Ici _) hf.continuousOn
    (fun t _ ↦ (hh t).differentiableWithinAt) ?_
  simpa only [interior_Ici, mem_Ioi] using hd

private theorem grow {u c : ℝ → ℂ} {w : ℝ → ℝ} {b : ℝ → ℂ}
    (hw : ∀ t, 0 < t → 0 < w t)
    (hu : ∀ t, DifferentiableAt ℝ u t)
    (hc : ∀ t, HasDerivAt c (b t * u t) t)
    (hb : ∀ t, (b t).re = 0)
    (he : ∀ t, ↑(w t) * deriv u t = c t)
    (h0 : c 0 = 0) :
    MonotoneOn (fun t ↦ dot (u t) (u t)) (Ici 0) := by
  have hd (t : ℝ) := dot_deriv (hc t) (hu t).hasDerivAt
  have hm : MonotoneOn (fun t ↦ dot (c t) (u t)) (Ici 0) := by
    refine inc (continuous_iff_continuousAt.mpr fun t ↦ (hd t).continuousAt)
      (fun t ht ↦ ?_) (fun t ↦ (hd t).differentiableAt)
    rw [(hd t).deriv, ← he t]
    simp only [dot, mul_re, mul_im, hb t, ofReal_re, ofReal_im]
    have := hw t ht
    nlinarith [mul_nonneg this.le (sq_nonneg (deriv u t).re),
      mul_nonneg this.le (sq_nonneg (deriv u t).im)]
  have hx (t : ℝ) := dot_deriv (hu t).hasDerivAt (hu t).hasDerivAt
  refine inc (continuous_iff_continuousAt.mpr fun t ↦ (hx t).continuousAt)
    (fun t ht ↦ ?_) (fun t ↦ (hx t).differentiableAt)
  have hz := hm (mem_Ici.mpr le_rfl) (mem_Ici.mpr ht.le) ht.le
  dsimp only at hz
  rw [h0, ← he t] at hz
  rw [(hx t).deriv]
  apply nonneg_of_mul_nonneg_right _ (hw t ht)
  simp only [dot, mul_re, mul_im, ofReal_re, ofReal_im, zero_re, zero_im] at *
  linarith

/-- A divergence form equation with zero flux at the origin. -/
structure Regular (p : ℝ → ℝ) (z : ℝ → ℂ) (f : ℝ → ℂ) : Prop where
  diff : ∀ t, DifferentiableAt ℝ f t
  initial : f 0 = 1
  equation : ∀ t, HasDerivAt (fun x ↦ ↑(p x) * deriv f x) (↑(p t) * z t * f t) t

variable {p : ℝ → ℝ} {z : ℝ → ℂ} {f g : ℝ → ℂ}

/-- For equal real potential the ratio of moduli is nondecreasing. -/
theorem monotone_ratio (hp : ∀ t, 0 < t → 0 < p t) (h0 : p 0 = 0)
    (hf : Regular p z f) (hg : Regular p (fun t ↦ ↑(z t).re) g)
    (hr : ∀ t, (g t).im = 0) (hn : ∀ t, g t ≠ 0) :
    MonotoneOn (fun t ↦ ‖f t‖ / ‖g t‖) (Ici 0) := by
  let c (x : ℝ) := ↑(p x) * deriv f x * g x - ↑(p x) * deriv g x * f x
  let b (x : ℝ) := ↑(p x) * (z x - ↑(z x).re) * (g x)^2
  let w (x : ℝ) := p x * ‖g x‖^2
  have hw (t : ℝ) (ht : 0 < t) : 0 < w t :=
    mul_pos (hp t ht) (pow_pos (norm_pos_iff.mpr (hn t)) _)
  have he (t : ℝ) : ↑(w t) = ↑(p t) * (g t)^2 := by
    have e : (‖g t‖ : ℂ)^2 = g t ^ 2 := by
      rw [← ofReal_pow, ← normSq_eq_norm_sq, normSq_apply]
      apply Complex.ext <;> simp [pow_two, hr]
    simp only [w, ofReal_mul, ofReal_pow, e]
  have hu (t : ℝ) := (hf.diff t).div (hg.diff t) (hn t)
  have hc (t : ℝ) : HasDerivAt c (b t * (f / g) t) t := by
    convert! ((hf.equation t).mul (hg.diff t).hasDerivAt).sub
      ((hg.equation t).mul (hf.diff t).hasDerivAt) using 1
    dsimp only [b, Pi.div_apply]
    have := hn t
    field_simp
    ring
  have hb (t : ℝ) : (b t).re = 0 := by
    simp [b, pow_two, hr]
  have hu' (t : ℝ) : ↑(w t) * deriv (f / g) t = c t := by
    rw [he, deriv_div (hf.diff t) (hg.diff t) (hn t)]
    unfold c
    have := hn t
    field_simp
  have h := grow hw hu hc hb hu' (by simp [c, h0])
  intro x hx y hy hxy
  have heq (t : ℝ) : dot ((f / g) t) ((f / g) t) = (‖f t‖ / ‖g t‖)^2 := by
    rw [← norm_div, ← normSq_eq_norm_sq]
    rfl
  have hle := h hx hy hxy
  dsimp only at hle
  rw [heq, heq] at hle
  exact (sq_le_sq₀ (by positivity) (by positivity)).mp hle

theorem compare (hp : ∀ t, 0 < t → 0 < p t) (h0 : p 0 = 0)
    (hf : Regular p z f) (hg : Regular p (fun t ↦ ↑(z t).re) g)
    (hr : ∀ t, (g t).im = 0) (hn : ∀ t, g t ≠ 0) {t : ℝ} (ht : 0 ≤ t) :
    ‖g t‖ ≤ ‖f t‖ := by
  have h := monotone_ratio hp h0 hf hg hr hn (mem_Ici.mpr le_rfl) ht ht
  simp only [hf.initial, hg.initial, norm_one, div_one] at h
  exact (one_le_div (norm_pos_iff.mpr (hn t))).mp h

end Mettapedia.Analysis.RadialComparison
