import Mettapedia.Analysis.RadialComparison
import Mettapedia.QuantumTheory.YangMills.SU2WilsonAveragedKernel
import Mathlib.Analysis.Calculus.ParametricIntegral

/-!
# Complex centers in the SU(2) Haar normalizer

The three left-invariant derivatives give the radial equation for the
continued normalizer. Comparing the equation with its real part bounds
the modulus from below when the bilinear squared radius has nonnegative
real part. This gives a region free of zeros for contour translations.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
noncomputable section

open MeasureTheory Set
open scoped Quaternion Topology

namespace Mettapedia.QuantumTheory.YangMills.SU2WilsonComplexNormalizer

open SU2WilsonBlockPilot SU2WilsonCoordinates SU2WilsonAveragedKernel
open Mettapedia.Analysis.RadialComparison

private lemma differentiate (f rate : ℝ → SU2 → ℂ)
    (hf : Continuous f.uncurry) (hr : Continuous rate.uncurry)
    (hd : ∀ t v, HasDerivAt (fun x ↦ f x v) (rate t v) t) (t : ℝ) :
    HasDerivAt (fun x ↦ ∫ v : SU2, f x v) (∫ v : SU2, rate t v) t := by
  let S := Icc (t - 1) (t + 1)
  have ht : t ∈ S := by constructor <;> linarith
  have : Nonempty S := ⟨⟨t, ht⟩⟩
  have : CompactSpace S := isCompact_iff_compactSpace.mp isCompact_Icc
  have hrc : Continuous (fun z : S × SU2 ↦ rate z.1 z.2) :=
    hr.comp (continuous_subtype_val.prodMap continuous_id)
  obtain ⟨z, hz⟩ := hrc.norm.exists_forall_ge (by simp)
  have hfs (x : ℝ) : Continuous (f x) := hf.comp (continuous_const.prodMk continuous_id)
  have hrs (x : ℝ) : Continuous (rate x) := hr.comp (continuous_const.prodMk continuous_id)
  have hS : S ∈ 𝓝 t := Icc_mem_nhds (by linarith) (by linarith)
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := (volume : Measure SU2)) (F := f) (F' := rate)
    (bound := fun _ ↦ ‖rate z.1 z.2‖) hS
    (Filter.Eventually.of_forall fun x ↦ (hfs x).aestronglyMeasurable)
    ((hfs t).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (hrs t).aestronglyMeasurable
    (Filter.Eventually.of_forall fun v x hx ↦ hz (⟨x,hx⟩,v))
    (integrable_const _) (Filter.Eventually.of_forall fun v x _ ↦ hd x v)).2

/-- Complex center acting on a real link by the bilinear pairing. -/
def linear (q : ℍ[ℂ]) (v : ℍ) : ℂ :=
  q.re * v.re + q.imI * v.imI + q.imJ * v.imJ + q.imK * v.imK

@[fun_prop] theorem continuous_linear (q : ℍ[ℂ]) : Continuous (linear q) := by
  let f : ℍ →ₗ[ℝ] ℂ := {
    toFun := linear q
    map_add' := by intro x y; simp [linear]; ring
    map_smul' := by intro a x; simp [linear, Complex.real_smul]; ring }
  exact f.continuous_of_finiteDimensional

def squaredRadius (q : ℍ[ℂ]) : ℂ :=
  q.re ^ 2 + q.imI ^ 2 + q.imJ ^ 2 + q.imK ^ 2

def normalizer (q : ℍ[ℂ]) (s : ℝ) : ℂ :=
  ∫ v : SU2, Complex.exp (↑s * linear q (quaternion v))

private def moment (q : ℍ[ℂ]) (s : ℝ) : ℂ :=
  ∫ v : SU2, linear q (quaternion v) * Complex.exp (↑s * linear q (quaternion v))

private theorem first (q : ℍ[ℂ]) (s : ℝ) :
    HasDerivAt (normalizer q) (moment q s) s := by
  refine differentiate (fun x v ↦ Complex.exp (↑x * linear q (quaternion v)))
    (fun x v ↦ linear q (quaternion v) * Complex.exp (↑x * linear q (quaternion v)))
    (by unfold Function.uncurry; fun_prop) (by unfold Function.uncurry; fun_prop) ?_ s
  intro t v
  simpa [mul_comm] using ((hasDerivAt_id' t).ofReal_comp.mul_const
    (linear q (quaternion v))).cexp

private def second (q : ℍ[ℂ]) (s : ℝ) : ℂ :=
  ∫ v : SU2, (linear q (quaternion v))^2 * Complex.exp (↑s * linear q (quaternion v))

private theorem moment_deriv (q : ℍ[ℂ]) (s : ℝ) :
    HasDerivAt (moment q) (second q s) s := by
  refine differentiate
    (fun x v ↦ linear q (quaternion v) * Complex.exp (↑x * linear q (quaternion v)))
    (fun x v ↦ (linear q (quaternion v))^2 * Complex.exp (↑x * linear q (quaternion v)))
    (by unfold Function.uncurry; fun_prop) (by unfold Function.uncurry; fun_prop) ?_ s
  intro t v
  convert! (((hasDerivAt_id' t).ofReal_comp.mul_const (linear q (quaternion v))).cexp.const_mul
    (linear q (quaternion v))) using 1
  simp
  ring

private lemma turn (e : ℍ) (he : e.re = 0) (hn : ‖e‖ = 1) (t : ℝ) :
    ∃ U : SU2, quaternion U = Real.cos t • (1 : ℍ) + Real.sin t • e := by
  let z := Real.cos t • (1 : ℍ) + Real.sin t • e
  have hz : ‖z‖ = 1 := by
    have h : ‖z‖^2 = 1 := by
      unfold z
      rw [norm_add_sq_real]
      have h0 : inner ℝ (1 : ℍ) e = 0 := by simp [Quaternion.inner_def, he]
      simp only [real_inner_smul_left, real_inner_smul_right, h0, norm_smul, norm_one, hn,
        Real.norm_eq_abs, mul_one, sq_abs, mul_zero, add_zero]
      exact Real.cos_sq_add_sin_sq _
    nlinarith [norm_nonneg z]
  exact ⟨sphereHomeomorph.symm ⟨z, by simp [hz]⟩,
    congrArg Subtype.val (sphereHomeomorph.apply_symm_apply _)⟩

private def rotate (a b : ℂ) (t : ℝ) := ↑(Real.cos t) * a + ↑(Real.sin t) * b

private lemma rotate_deriv (a b : ℂ) (t : ℝ) :
    HasDerivAt (rotate a b) (rotate b (-a) t) t := by
  convert! ((Real.hasDerivAt_cos t).ofReal_comp.mul_const a).add
    ((Real.hasDerivAt_sin t).ofReal_comp.mul_const b) using 1
  simp [rotate]
  ring

private lemma rotate_linear (q : ℍ[ℂ]) (a b : ℍ) (t : ℝ) :
    linear q (Real.cos t • a + Real.sin t • b) = rotate (linear q a) (linear q b) t := by
  simp [linear, rotate]
  ring

private def turned (q : ℍ[ℂ]) (s : ℝ) (e : ℍ) :=
  ∫ v : SU2, linear q (e * quaternion v) ^ 2 * Complex.exp (↑s * linear q (quaternion v))

private lemma ward (q : ℍ[ℂ]) (s : ℝ) (e : ℍ)
    (he : e.re = 0) (hn : ‖e‖ = 1) (hsq : e * e = -1) :
    ↑s * turned q s e = moment q s := by
  let a (v : SU2) := linear q (quaternion v)
  let b (v : SU2) := linear q (e * quaternion v)
  let u (t : ℝ) (v : SU2) := rotate (a v) (b v) t
  let w (t : ℝ) (v : SU2) := rotate (b v) (-a v) t
  let f (t : ℝ) (v : SU2) := w t v * Complex.exp (↑s * u t v)
  let rate (t : ℝ) (v : SU2) := (↑s * (w t v)^2 - u t v) * Complex.exp (↑s * u t v)
  have hd (t : ℝ) (v : SU2) : HasDerivAt (fun x ↦ f x v) (rate t v) t := by
    have hu : HasDerivAt (fun x ↦ u x v) (w t v) t := rotate_deriv _ _ _
    have hw : HasDerivAt (fun x ↦ w x v) (-u t v) t := by
      convert! rotate_deriv (b v) (-a v) t using 1
      unfold u rotate
      ring
    convert! hw.mul (hu.const_mul (s : ℂ)).cexp using 1
    unfold rate
    ring
  have hi (t : ℝ) : (∫ v : SU2, f t v) =
      ∫ v : SU2, b v * Complex.exp (↑s * a v) := by
    obtain ⟨U, hU⟩ := turn e he hn t
    rw [← integral_mul_left_eq_self (fun v ↦ b v * Complex.exp (↑s * a v)) U]
    refine integral_congr_ae (Filter.Eventually.of_forall fun v ↦ ?_)
    have ha : a (U*v) = u t v := by
      simp only [a, u, b, quaternion_mul, hU, add_mul, smul_mul_assoc, one_mul, rotate_linear]
    have hb : b (U*v) = w t v := by
      have hh : linear q (-quaternion v) = -a v := by
        simp [a, linear]
        ring
      dsimp only [b]
      rw [quaternion_mul, hU, add_mul, smul_mul_assoc, smul_mul_assoc, one_mul, mul_add,
        mul_smul_comm, mul_smul_comm, ← mul_assoc, hsq, neg_one_mul, rotate_linear, hh]
    dsimp only [f]
    rw [ha, hb]
  have hi' := differentiate f rate
    (by unfold Function.uncurry f w u a b rotate; fun_prop)
    (by unfold Function.uncurry rate w u a b rotate; fun_prop) hd 0
  simp_rw [hi] at hi'
  have hz := hi'.unique (hasDerivAt_const _ _)
  have eq (v : SU2) : rate 0 v =
      (s : ℂ) * (b v ^ 2 * Complex.exp (↑s * a v)) - a v * Complex.exp (↑s * a v) := by
    simp [rate, w, u, rotate]
    ring
  simp_rw [eq] at hz
  have ci {k : SU2 → ℂ} (hk : Continuous k) : Integrable k :=
    hk.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [integral_sub (ci (by unfold a b; fun_prop)) (ci (by unfold a; fun_prop)),
    integral_const_mul] at hz
  exact sub_eq_zero.mp hz

private def i : ℍ := ⟨0,1,0,0⟩
private def j : ℍ := ⟨0,0,1,0⟩
private def k : ℍ := ⟨0,0,0,1⟩

private lemma sum_squares (q : ℍ[ℂ]) (v : SU2) :
    linear q (quaternion v)^2 + linear q (i * quaternion v)^2 +
    linear q (j * quaternion v)^2 + linear q (k * quaternion v)^2 = squaredRadius q := by
  have h := congrArg Complex.ofReal (normSq_quaternion v)
  rw [Quaternion.normSq_def'] at h
  push_cast at h
  simp [linear, i, j, k, squaredRadius, Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul,
    Quaternion.imK_mul]
  linear_combination (q.re^2 + q.imI^2 + q.imJ^2 + q.imK^2) * h

private lemma radial_equation (q : ℍ[ℂ]) (s : ℝ) :
    (s : ℂ) * second q s + 3 * moment q s = ↑s * squaredRadius q * normalizer q s := by
  have ci {k : SU2 → ℂ} (hk : Continuous k) : Integrable k :=
    hk.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have he : second q s + turned q s i + turned q s j + turned q s k =
      squaredRadius q * normalizer q s := by
    unfold second turned normalizer
    rw [← integral_add (ci (by fun_prop)) (ci (by fun_prop)),
      ← integral_add (ci (by fun_prop)) (ci (by fun_prop)),
      ← integral_add (ci (by fun_prop)) (ci (by fun_prop)), ← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun v ↦ ?_)
    dsimp only
    rw [← add_mul, ← add_mul, ← add_mul, sum_squares]
  have axis (e : ℍ) (he : e.re = 0) (hn : Quaternion.normSq e = 1) (hs : e * e = -1) :
      ↑s * turned q s e = moment q s := by
    rw [Quaternion.normSq_eq_norm_mul_self] at hn
    exact ward q s e he (by nlinarith [norm_nonneg e]) hs
  have hi := axis i rfl (by norm_num [i, Quaternion.normSq_def'])
    (by ext <;> norm_num [i])
  have hj := axis j rfl (by norm_num [j, Quaternion.normSq_def'])
    (by ext <;> norm_num [j])
  have hk := axis k rfl (by norm_num [k, Quaternion.normSq_def'])
    (by ext <;> norm_num [k])
  linear_combination ↑s * he - hi - hj - hk

/-- The angular Ward identities give the radial equation for a
complex center without taking a complex square root. -/
theorem regular (q : ℍ[ℂ]) :
    Regular (fun t ↦ t^3) (fun _ ↦ squaredRadius q) (normalizer q) where
  diff t := (first q t).differentiableAt
  initial := by simp [normalizer]
  equation t := by
    simp_rw [fun x ↦ (first q x).deriv]
    convert! (((hasDerivAt_id' t).pow 3).ofReal_comp.mul (moment_deriv q t)) using 1
    simp only [Pi.pow_apply]
    push_cast
    linear_combination -(t : ℂ)^2 * radial_equation q t

private def axis (r : ℝ) : ℍ[ℂ] := ⟨r,0,0,0⟩

private lemma axis_eq (r t : ℝ) :
    normalizer (axis r) t = ↑(Z t (r • (1 : ℍ))) := by
  unfold normalizer Z
  rw [← integral_complex_ofReal]
  refine integral_congr_ae (Filter.Eventually.of_forall fun v ↦ ?_)
  simp [axis, linear, weight, pairing_eq_re, Complex.ofReal_exp]

/-- Modulus lower bound including zero real part of the squared radius. -/
theorem lower (q : ℍ[ℂ]) {s r : ℝ} (hs : 0 ≤ s) (hr : r^2 = (squaredRadius q).re) :
    Z s (r • (1 : ℍ)) ≤ ‖normalizer q s‖ := by
  have he : squaredRadius (axis r) = ↑(squaredRadius q).re := by
    simp [squaredRadius, axis, ← Complex.ofReal_pow, hr]
  have hg := regular (axis r)
  rw [he] at hg
  have hn (t : ℝ) : normalizer (axis r) t ≠ 0 := by
    rw [axis_eq]
    exact Complex.ofReal_ne_zero.mpr (Z_pos _ _).ne'
  have hl := Mettapedia.Analysis.RadialComparison.compare
    (fun t ht ↦ by positivity) (by simp) (regular q) hg
    (fun t ↦ by simp [axis_eq]) hn hs
  simpa only [axis_eq, Complex.norm_real, Real.norm_of_nonneg (Z_pos _ _).le] using hl

theorem nonzero (q : ℍ[ℂ]) {s : ℝ} (hs : 0 ≤ s) (hq : 0 ≤ (squaredRadius q).re) :
    normalizer q s ≠ 0 :=
  norm_ne_zero_iff.mp ((Z_pos _ _).trans_le (lower q hs (Real.sq_sqrt hq))).ne'

end Mettapedia.QuantumTheory.YangMills.SU2WilsonComplexNormalizer
