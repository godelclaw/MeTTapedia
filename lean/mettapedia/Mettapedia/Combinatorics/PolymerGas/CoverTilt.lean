import Mettapedia.Combinatorics.PolymerGas.CoverNonlinear

/-!
# Changing a normalized local probability kernel

Use the law at a fixed field as the probability measure. The varying
density is then an exponential tilt. A second tilt changes the
normalizer. The estimate is linear in the second tilt and works on
the same Taylor radius, uniformly in the derivative order. It charges
no price for the size of the original density.
-/

noncomputable section
set_option autoImplicit false
open MeasureTheory Filter Finset Topology Mettapedia.Analysis
open scoped ContDiff

namespace Mettapedia.Combinatorics.PolymerGas

variable {E Ω : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace Ω] {n : ℕ} {R m : ℝ} {x : E} {f g : E → ℝ}

theorem taylorSize_mul_le (hR : 0 < R) (hf : ContDiffAt ℝ n f x)
    (hg : ContDiffAt ℝ n g x) :
    taylorSize n R (fun y => f y * g y) x ≤ taylorSize n R f x * taylorSize n R g x := by
  let H : Fin 2 → E → ℝ := ![f,g]
  have hs : ∀ i, ContDiffAt ℝ n (H i) x := by
    intro i; fin_cases i
    · exact hf
    · exact hg
  simpa [H,Fin.prod_univ_two] using
    (taylorSize_prod (f := H) (M := fun i => taylorSize n R (H i) x)
      univ hR hs fun _ => le_rfl)

theorem taylorSize_small_exp (hR : 0 < R) (hf : ContDiffAt ℝ n f x)
    (hb : taylorSize n R f x ≤ m) (hm : m ≤ 1) :
    taylorSize n R (fun y => Real.exp (f y) - 1) x ≤ 2*m := by
  have hp := (norm_nonneg _).trans ((value_le_taylorSize hR.le _ _ _).trans hb)
  refine (taylorSize_exp_increment hR hf hb).trans ?_
  exact (le_abs_self _).trans ((Real.abs_exp_sub_one_le
    ((abs_of_nonneg hp).trans_le hm)).trans_eq (by rw [abs_of_nonneg hp]))

theorem taylorSize_small_log (hR : 0 < R) (hf : ContDiffAt ℝ n f x)
    (hb : taylorSize n R f x ≤ m) (hm : m ≤ 1/2) :
    taylorSize n R (fun y => Real.log (1 + f y)) x ≤ 2*m := by
  have hv := (value_le_taylorSize hR.le _ _ _).trans hb
  rw [Real.norm_eq_abs] at hv
  have hp := (abs_nonneg _).trans hv
  have hu : 1 + f x ≠ 0 := by linarith [(abs_le.mp hv).1]
  have he := taylorSize_add_le hR (((contDiffAt_const.add hf).log hu).sub hf) hf
  simp only [sub_add_cancel] at he
  refine he.trans ((add_le_add (taylorSize_log_remainder hR hf hb (by linarith)) hb).trans ?_)
  have hz : 0 < 1-m := by linarith
  have hh := Real.log_le_sub_one_of_pos (inv_pos.mpr hz)
  rw [Real.log_inv] at hh
  have hc : (1-m)⁻¹ ≤ 2*m+1 := by
    rw [inv_le_iff_one_le_mul₀ hz]; nlinarith
  linarith

theorem taylorSize_congr (he : f =ᶠ[𝓝 x] g) :
    taylorSize n R f x = taylorSize n R g x := by
  unfold taylorSize taylorCost
  exact sum_congr rfl fun k _ => by dsimp only; rw [(he.iteratedFDeriv ℝ k).eq_of_nhds]

theorem taylorSize_quotient (hR : 0 < R) (hf : ContDiffAt ℝ n f x)
    (hg : ContDiffAt ℝ n g x) (hb : taylorSize n R f x ≤ 3*m)
    (hp : taylorSize n R g x ≤ 1/8) :
    ContDiffAt ℝ n (fun y => f y / (1 + g y)) x ∧
    taylorSize n R (fun y => f y / (1 + g y)) x ≤ 4*m := by
  let h := fun y => f y / (1 + g y)
  have hc := (value_le_taylorSize hR.le _ _ _).trans hp
  rw [Real.norm_eq_abs] at hc
  have hz : 1 + g x ≠ 0 := by linarith [(abs_le.mp hc).1]
  have hh : ContDiffAt ℝ n h x := hf.div (contDiffAt_const.add hg) hz
  have he : h =ᶠ[𝓝 x] fun y => f y + -(g y * h y) := by
    filter_upwards [((continuousAt_const.add hg.continuousAt).eventually_ne hz)] with y hy
    change 1 + g y ≠ 0 at hy
    dsimp only [h]
    field_simp
    ring
  have hw : taylorSize n R h x = taylorSize n R (fun y => f y + -(g y * h y)) x := by
    exact taylorSize_congr he
  refine ⟨hh,?_⟩
  have hd := taylorSize_add_le hR hf (hg.mul hh).neg
  rw [taylorSize_neg] at hd
  have hu := hw.trans_le hd
  have hv := taylorSize_mul_le hR hg hh
  have ht := (norm_nonneg _).trans (value_le_taylorSize hR.le n h x)
  change taylorSize n R h x ≤ _
  linarith [hv.trans (mul_le_mul_of_nonneg_right hp ht)]


theorem taylorSize_exp_difference (hR : 0 < R) (hf : ContDiffAt ℝ n f x)
    (hg : ContDiffAt ℝ n g x) (hb : taylorSize n R f x ≤ 1 / 16)
    (hp : taylorSize n R g x ≤ m) (hm : m ≤ 1) :
    taylorSize n R (fun y => Real.exp (f y + g y) - Real.exp (f y)) x ≤ 3*m := by
  let p := fun y => Real.exp (f y) - 1
  let q := fun y => Real.exp (g y) - 1
  have ha : ContDiffAt ℝ n p x := hf.exp.sub contDiffAt_const
  have hc : ContDiffAt ℝ n q x := hg.exp.sub contDiffAt_const
  have hv : taylorSize n R p x ≤ 1/8 :=
    (taylorSize_small_exp hR hf hb (by norm_num)).trans (by norm_num)
  have hw : taylorSize n R q x ≤ 2*m := taylorSize_small_exp hR hg hp hm
  have he : (fun y => Real.exp (f y + g y) - Real.exp (f y)) =
      (fun y => q y + p y * q y) := by
    funext y
    rw [Real.exp_add]
    unfold p q
    ring
  have ht := (norm_nonneg _).trans (value_le_taylorSize hR.le n q x)
  rw [he]
  refine (taylorSize_add_le hR hc (ha.mul hc)).trans ?_
  have hd := (taylorSize_mul_le hR ha hc).trans (mul_le_mul_of_nonneg_right hv ht)
  linarith

variable [FiniteDimensional ℝ E] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {s : Set E} {A B : Ω → E → ℝ}

def tiltMass (μ : Measure Ω) (A : Ω → E → ℝ) (y : E) :=
  ∫ w, Real.exp (A w y) ∂μ

omit [FiniteDimensional ℝ E] in
private theorem integrable_exp (hR : 0 < R)
    (ha : StronglyMeasurable fun w => A w x)
    (hb : ∀ w, taylorSize n R (A w) x ≤ m) :
    Integrable (fun w => Real.exp (A w x)) μ := by
  refine (integrable_const (Real.exp m)).mono
    ((Real.continuous_exp.comp_stronglyMeasurable ha).aestronglyMeasurable)
    (ae_of_all _ fun w => ?_)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, Real.abs_exp, Real.abs_exp, Real.exp_le_exp]
  exact (Real.le_norm_self _).trans ((value_le_taylorSize hR.le _ _ _).trans (hb w))

/-- The probability μ may be the full posterior at a prescribed field.
The estimate is on the logarithm of the ratio of normalizers. -/
theorem taylorSize_log_tilt (hs : IsOpen s) (hx : x ∈ s) (hR : 0 < R)
    (ha : ∀ y ∈ s, StronglyMeasurable fun w => A w y)
    (hb : ∀ y ∈ s, StronglyMeasurable fun w => B w y)
    (hc : ∀ w, ∀ y ∈ s, ContDiffAt ℝ n (A w) y)
    (hd : ∀ w, ∀ y ∈ s, ContDiffAt ℝ n (B w) y)
    (he : ∀ w, ∀ y ∈ s, taylorSize n R (A w) y ≤ 1 / 16)
    (hf : ∀ w, ∀ y ∈ s, taylorSize n R (B w) y ≤ m) (hm : m ≤ 1/8) :
    ContDiffAt ℝ n (fun y => Real.log (tiltMass μ (A+B) y / tiltMass μ A y)) x ∧
    taylorSize n R (fun y => Real.log (tiltMass μ (A+B) y / tiltMass μ A y)) x ≤ 8*m := by
  let P (w : Ω) (y : E) := Real.exp (A w y) - 1
  let H (w : Ω) (y : E) := Real.exp (A w y + B w y) - Real.exp (A w y)
  let p := fun y => ∫ w, P w y ∂μ
  let h := fun y => ∫ w, H w y ∂μ
  have hP : ContDiffAt ℝ n p x ∧ taylorSize n R p x ≤ 1 / 8 := by
    refine taylorSize_integral (h := P) hs hx hR (fun y hy =>
        (Real.continuous_exp.comp_stronglyMeasurable (ha y hy)).sub stronglyMeasurable_const)
      (fun w y hy => (hc w y hy).exp.sub contDiffAt_const) ?_
    exact fun w y hy => (taylorSize_small_exp hR (hc w y hy) (he w y hy)
      (by norm_num)).trans (by norm_num)
  have hH : ContDiffAt ℝ n h x ∧ taylorSize n R h x ≤ 3*m :=
    taylorSize_integral (h := H) hs hx hR
      (fun y hy => (Real.continuous_exp.comp_stronglyMeasurable
        ((ha y hy).add (hb y hy))).sub (Real.continuous_exp.comp_stronglyMeasurable (ha y hy)))
      (fun w y hy => ((hc w y hy).add (hd w y hy)).exp.sub (hc w y hy).exp)
      (fun w y hy => taylorSize_exp_difference hR (hc w y hy) (hd w y hy)
        (he w y hy) (hf w y hy) (by linarith))
  have hq := taylorSize_quotient hR hH.1 hP.1 hH.2 hP.2
  have hval {u : E → ℝ} {M : ℝ} (hu : taylorSize n R u x ≤ M) : |u x| ≤ M := by
    simpa only [Real.norm_eq_abs] using (value_le_taylorSize hR.le _ _ _).trans hu
  have hw : 1 + p x ≠ 0 := by linarith [(abs_le.mp (hval hP.2)).1]
  have hw' : 1 + h x / (1 + p x) ≠ 0 := by linarith [(abs_le.mp (hval hq.2)).1]
  have hEq : (fun y => Real.log (tiltMass μ (A+B) y / tiltMass μ A y)) =ᶠ[𝓝 x]
      (fun y => Real.log (1+h y/(1+p y))) := by
    filter_upwards [hs.mem_nhds hx, (continuousAt_const.add hP.1.continuousAt).eventually_ne hw]
      with y hy hn
    change 1 + p y ≠ 0 at hn
    have hu : Integrable (fun w => Real.exp (A w y)) μ :=
      integrable_exp hR (ha y hy) (fun w => he w y hy)
    have hv : Integrable (fun w => Real.exp (A w y + B w y)) μ :=
      integrable_exp (A := A+B) (m := 1/16+m) hR ((ha y hy).add (hb y hy))
        (fun w => (taylorSize_add_le hR (hc w y hy) (hd w y hy)).trans
          (add_le_add (he w y hy) (hf w y hy)))
    have hu' : 1 + p y = tiltMass μ A y := by
      unfold p P tiltMass
      rw [integral_sub hu (integrable_const _)]
      simp
    have hv' : h y = tiltMass μ (A+B) y - tiltMass μ A y := integral_sub hv hu
    rw [hu'] at hn
    rw [hv',hu',sub_div,div_self hn]
    congr 1
    ring
  exact ⟨((contDiffAt_const.add hq.1).log hw').congr_of_eventuallyEq hEq,
    (taylorSize_congr hEq).trans_le
      ((taylorSize_small_log hR hq.1 hq.2 (by linarith)).trans_eq (by ring))⟩

end Mettapedia.Combinatorics.PolymerGas
