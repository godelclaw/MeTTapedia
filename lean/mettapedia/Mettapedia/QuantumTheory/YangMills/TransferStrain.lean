import Mettapedia.QuantumTheory.YangMills.TransferAspect

/-!
# A single volume-preserving shape derivative suffices

The measurement is on tori with one period four times the others.
Changing all three spatial sides from x to t while keeping four-volume
fixed changes the time period from 4x to 4x^4/t^3. The convention for
strain is minus four times the relative change of the spatial side.
-/

set_option autoImplicit false
noncomputable section
open Real Set Filter Topology

namespace Mettapedia.QuantumTheory.YangMills.TransferDefect.Band

def stretch (F : Boxes) (x : ℝ) := F (4*x) x x x - diagonal F x

def deform (F : Boxes) (x t : ℝ) := F (4*x^4/t^3) t t t

/-- This specifies a derivative on the positive-volume orbit alone. -/
def Strain (F : Boxes) (x j : ℝ) : Prop :=
  HasDerivAt (deform F x) (-4*j/x) x

namespace CutConvex
variable {F : Boxes} (h : CutConvex F) {x z : ℝ}
include h

theorem continuous_stretch (hx : 0 < x) : ContinuousAt (stretch F) x :=
  (h.continuous (continuousAt_id.const_mul 4) continuousAt_id continuousAt_id
    continuousAt_id (by simpa using show 0 < 4*x by positivity) hx hx hx).sub
      (h.continuous_cube hx)

private lemma deformed (hx : 0 < x) (hz : x < z) (hh : z ≤ 4*x^4/z^3) :
    (4*(z+x)*(z^2+x^2)/(3*z^4))*stretch F z ≤
      (F (4*z) z z z - deform F x z)/(z-x) := by
  have hp := hx.trans hz
  have h₀ : 0 < 4*x^4/z^3 := by positivity
  have h₁ : 4*x^4/z^3 < 4*z := by
    rw [div_lt_iff₀ (by positivity)]
    linarith only [pow_lt_pow_left₀ hz hx.le (by decide : (4:ℕ) ≠ 0)]
  have he := (h.cut z z z hp hp hp).secant_mono (a := 4*z) (x := z) (y := 4*x^4/z^3) (by positivity : 0 < 4*z)
    hp h₀ (by linarith) h₁.ne
  have hb := he hh
  rw [show z-4*z=-(3*z) by ring, show 4*x^4/z^3 - 4*z = -(4*z-4*x^4/z^3) by ring,
    div_neg,div_neg,← neg_div,← neg_div,neg_sub,neg_sub] at hb
  refine le_trans (b := ((F (4*z) z z z-F z z z z)/(3*z)) *
      ((4*z-4*x^4/z^3)/(z-x))) (le_of_eq ?_) ?_
  · unfold stretch diagonal
    field_simp [(sub_pos.mpr hz).ne']
    ring
  exact (mul_le_mul_of_nonneg_right hb
    (div_pos (sub_pos.mpr h₁) (sub_pos.mpr hz)).le).trans_eq (by
      unfold deform
      rw [← mul_div_assoc,div_mul_cancel₀ _ (sub_pos.mpr h₁).ne'])

/-- Control the slope toward larger sizes using only the shape response.
Separate convexity supplies both the time and cube comparisons. -/
theorem strain_slope (hx : 0 < x) {j r : ℝ} (hd : Strain F x j)
    (hr : 4*(j-stretch F x)/x < r) :
    ∀ᶠ z in 𝓝[>] x, slope (fun t => -stretch F t) x z < r := by
  let W z := 4*(z+x)*(z^2+x^2)/(3*z^4)*stretch F z
  have hw : ContinuousAt W x := by
    unfold W
    have hc := h.continuous_stretch hx
    have hf : ContinuousAt (fun z : ℝ => 4*(z+x)*(z^2+x^2)/(3*z^4)) x := by
      fun_prop (disch := positivity)
    exact hf.mul hc
  have hm : Tendsto (fun z => slope (deform F x) x z + W z) (𝓝[>] x)
      (𝓝 (-4*j/x + W x)) :=
    ((hasDerivAt_iff_tendsto_slope.1 hd).mono_left (nhdsGT_le_nhdsNE _)).add
      (hw.tendsto.mono_left nhdsWithin_le_nhds)
  have he : 4*((F (4*x) x x x - diagonal F x)/(4*x-x)) =
      4*(j-stretch F x)/x + (-4*j/x + W x) := by
    unfold W stretch
    rw [show 4*x-x=3*x by ring]
    field_simp
    ring
  obtain ⟨a,hal,har⟩ := exists_between (add_lt_add_left hr (-4*j/x + W x))
  have h₀ : ∀ᶠ z in 𝓝 x, z < 4*x^4/z^3 := by
    have H : ContinuousAt (fun z => 4*x^4/z^3) x := by fun_prop (disch := positivity)
    apply continuousAt_id.eventually_lt H
    change x < 4*x^4/x^3
    field_simp
    linarith
  filter_upwards [self_mem_nhdsWithin,h₀.filter_mono nhdsWithin_le_nhds,
    h.cube_slope hx (by linarith : x < 4*x) (he.trans_lt hal),
    hm.eventually (lt_mem_nhds (show a-r < -4*j/x + W x by linarith))]
    with z hz hz' h₁ h₂
  have hb := h.deformed hx hz hz'.le
  have he' : deform F x x = F (4*x) x x x := by
    unfold deform
    rw [show 4*x^4/x^3=4*x by field_simp]
  change a-r < slope (deform F x) x z + W z at h₂
  rw [slope_def_field,he'] at h₂
  rw [slope_def_field] at h₁ ⊢
  change W z ≤ _ at hb
  unfold stretch
  simp only [sub_div,neg_div] at h₁ h₂ hb ⊢
  linarith only [h₁,h₂,hb]

/-- A positive excess over the upper strain bound would grow at least
cubically. A quadratic upper bound on the stretch excludes that case. -/
theorem strain_bound (hx : 0 < x) {j : ℝ → ℝ} {a C : ℝ}
    (hu : ∀ t, x ≤ t → stretch F t ≤ C*t^2)
    (hd : ∀ t, x ≤ t → Strain F t (j t))
    (hj : ∀ t, x ≤ t → j t ≤ a) : stretch F x ≤ a := by
  by_contra! hno
  let c := (stretch F x-a)/x^3
  have hc : 0 < c := div_pos (sub_pos.mpr hno) (by positivity)
  have he (t : ℝ) (ht : x ≤ t) : a+c*t^3 ≤ stretch F t := by
    let B u := -(a+c*u^3)
    let L u := 4*(j u-stretch F u)/u
    have H (u) (hu' : u ∈ Ico x t) (r : ℝ) (hr : L u < r) :
        ∃ᶠ z in 𝓝[>] u, slope (fun v => -stretch F v) u z < r :=
      (h.strain_slope (hx.trans_le hu'.1) (hd u hu'.1) hr).frequently
    have hB (u) : HasDerivAt B (-(c*(3*u^2))) u := by
      have hd' := (((hasDerivAt_pow 3 u).const_mul c).const_add a).neg
      norm_num at hd'
      exact hd'
    have h₀ : -stretch F x ≤ B x := by unfold B c; rw [div_mul_cancel₀ _ (by positivity)]; linarith
    have hh : -stretch F t ≤ B t := by
      refine image_le_of_liminf_slope_right_lt_deriv_boundary
        (fun u hv => (h.continuous_stretch (hx.trans_le hv.1)).neg.continuousWithinAt)
        H h₀ (B' := fun u => -(c*(3*u^2))) hB ?_ ⟨ht,le_rfl⟩
      intro u hv hh
      have hp := hx.trans_le hv.1
      change -stretch F u = -(a+c*u^3) at hh
      unfold L
      rw [div_lt_iff₀ hp]
      linarith only [hj u hv.1,hh,show 0 < c*u^3 by positivity]
    exact neg_le_neg_iff.mp hh
  obtain ⟨t,ht,hl,hk⟩ := ((eventually_ge_atTop x).and
    ((eventually_gt_atTop ((C+|a|)/c)).and (eventually_gt_atTop 1))).exists
  have ht0 := hx.trans_le ht
  have h₁ := mul_lt_mul_of_pos_right ((div_lt_iff₀ hc).1 hl) (show 0 < t^2 by positivity)
  have h₂ := mul_le_mul_of_nonneg_left (show 1 ≤ t^2 by nlinarith) (abs_nonneg a)
  linarith only [h₁,h₂,he t ht,hu t ht,neg_le_abs a]

end CutConvex

namespace Law

variable {ι : Type*} {Z : Boxes} {E : Energy ι}
variable (h : Law Z E)
include h

theorem stretch_le {x : ℝ} (hx : 0 < x) :
    stretch (logBox Z) x ≤ 3 * log (diagonal Z x) := by
  have hp := zero_lt_one.trans_le (h.one hx)
  have he : Z (4*x) x x x ≤ diagonal Z x ^ 4 := by
    have hh := (h.cut x x x x hx hx hx hx).mul_right (diagonal Z x ^ 3)
    change HasSum _ (diagonal Z x * diagonal Z x ^ 3) at hh
    rw [show diagonal Z x * diagonal Z x ^ 3 = diagonal Z x ^ 4 by ring] at hh
    refine hasSum_le ?_ (h.cut _ _ _ _ (by positivity) hx hx hx) hh
    intro i
    change exp (-(4*x)*E x x x i) ≤ exp (-x*E x x x i) * diagonal Z x ^ 3
    rw [show -(4*x)*E x x x i = -x*E x x x i + 3*(-x*E x x x i) by ring,exp_add,
      show 3*(-x*E x x x i) = (↑(3:ℕ):ℝ)*(-x*E x x x i) by norm_num,exp_nat_mul]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (exp_pos _).le (h.term hx hx hx hx i) 3)
      (exp_pos _).le
  have hl := log_le_log (h.pos (by positivity : 0 < 4*x) hx hx hx) he
  rw [log_pow] at hl
  push_cast at hl
  change log (Z (4*x) x x x) - log (diagonal Z x) ≤ _
  linarith

/-- A bound for the signed response at aspect four. The derivative
is required only on the indicated fixed-volume curves. -/
theorem strain_gap {a C : ℝ} {j : ℝ → ℝ} (ha : 0 < a) (ha' : a < 1/4)
    (hb : ∀ᶠ x in atTop, log (diagonal Z x) ≤ C*x^2)
    (hd : ∀ᶠ x in atTop, Strain (logBox Z) x (j x))
    (hj : ∀ᶠ x in atTop, j x ≤ 3*(a/log x)) :
    ∃ (N : ℕ) (s : ℝ), 0 < N ∧ 0 < s ∧
      ∀ t, s ≤ t → ∃ B : Set ι, B.Finite ∧ B.ncard = N ∧
        (∀ i ∈ B, (t * E t t t i)^2 ≤ exp (-(log 2 / (2*s))*t)) ∧
        (∀ i ∉ B, log 2 / (2*s) ≤ E t t t i) := by
  obtain ⟨y,hy⟩ := eventually_atTop.1 (hb.and (hd.and hj))
  have hg : ∀ᶠ x in atTop, log (Z (4*x) x x x) - log (diagonal Z x) ≤ 3*(a/log x) := by
    filter_upwards [eventually_gt_atTop 1,eventually_ge_atTop y] with x hx hxy
    have hp := zero_lt_one.trans hx
    refine h.convex_log.strain_bound hp (C := 3*C) (j := j) ?_ ?_ ?_
    · intro t ht
      exact (h.stretch_le (hp.trans_le ht)).trans (by
        linarith only [(hy t (hxy.trans ht)).1])
    · exact fun t ht => (hy t (hxy.trans ht)).2.1
    intro t ht
    exact (hy t (hxy.trans ht)).2.2.trans
      (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left ha.le (log_pos hx)
        (log_le_log hp ht)) (by norm_num))
  obtain ⟨N,s,hN,hs,hu⟩ := h.enter_fourth (h.fourth_small ha ha' hg)
  refine ⟨N,s,hN,hs,?_⟩
  intro t ht
  have ht' := hs.trans_le ht
  exact spectral_gap h.spectral hs hu ht (E t t t)
    (fun _ _ => h.cut _ _ _ _ (by positivity) ht' ht' ht')

end Law

end Mettapedia.QuantumTheory.YangMills.TransferDefect.Band
