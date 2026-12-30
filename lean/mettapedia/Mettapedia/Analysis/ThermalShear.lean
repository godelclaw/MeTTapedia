import Mathlib.Analysis.Complex.BorelCaratheodory
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# Rigidity of a response under a shear of its sources

The first estimate is for a row of a thermal array. A one-sided real-part
bound with linear growth in the slow source suffices to make that response
independent of the other source. The second estimate compares the row
with a full trace under a shift. Analytic continuation turns a real shift
into an exponential tilt. The cost of the tilt is independent of the
other source, ruling out a nonzero slow response.
-/

set_option autoImplicit false
noncomputable section

open Complex Metric Filter Topology
namespace Mettapedia.Analysis.ThermalShear

private theorem constant_of_bound {f : ℂ → ℂ} (hd : Differentiable ℂ f)
    {C : ℝ} (hb : ∀ z, ‖f z‖ ≤ C) (z : ℂ) : f z = f 0 := by
  apply hd.apply_eq_apply_of_bounded
  exact isBounded_range_iff.mpr ⟨C + C, fun x y =>
    (dist_le_norm_add_norm _ _).trans (add_le_add (hb x) (hb y))⟩

/-- The intercept may be arbitrarily large. Only the linear growth coefficient
is used in the estimate of the slope. -/
theorem affine {f : ℂ → ℂ} (hd : Differentiable ℂ f) {A C : ℝ} (hc : 0 ≤ C)
    (hg : ∀ w, (f w).re ≤ A + C * ‖w‖) :
    ‖deriv f 0‖ ≤ 4 * (C + 1) ∧ ∀ w, f w = f 0 + w * deriv f 0 := by
  have hb (w : ℂ) (hw : w ≠ 0) : ‖dslope f 0 w‖ ≤ 4 * (C + 1) := by
    let R : ℝ := 2 * ‖w‖ + |A| + ‖f 0‖ + 1
    have hr : 0 < R := by unfold R; positivity
    have hwR : ‖w‖ < R := by unfold R; linarith [abs_nonneg A, norm_nonneg w, norm_nonneg (f 0)]
    have hu : Set.MapsTo (fun t => f t - f 0) (ball (0 : ℂ) R)
        {s | s.re ≤ (C+1) * R} := by
      intro t ht
      simp only [Set.mem_ofPred, sub_re]
      have hR : A - (f 0).re ≤ R := by
        unfold R
        linarith [le_abs_self A, neg_le_abs (f 0).re, abs_re_le_norm (f 0), norm_nonneg w]
      linarith [hg t, mul_le_mul_of_nonneg_left (mem_ball_zero_iff.mp ht).le hc]
    have h := borelCaratheodory_zero (by positivity : 0 < (C+1) * R)
      (hd.sub_const (f 0)).differentiableOn hu hr (mem_ball_zero_iff.mpr hwR) (sub_self _)
    change ‖f w - f 0‖ ≤ _ at h
    have he := sub_smul_dslope f 0 w
    rw [sub_zero, smul_eq_mul] at he
    rw [← he, norm_mul] at h
    have hl := (le_div_iff₀ (sub_pos.mpr hwR)).mp h
    have h2 : R ≤ 2 * (R - ‖w‖) := by
      unfold R; linarith [abs_nonneg A, norm_nonneg (f 0)]
    apply le_of_mul_le_mul_left _ (mul_pos (norm_pos_iff.mpr hw) (sub_pos.mpr hwR))
    nlinarith only [hl, mul_le_mul_of_nonneg_left h2 (show 0 ≤ (2 * (C+1)) * ‖w‖ by positivity)]
  have hs : Differentiable ℂ (dslope f 0) := differentiableOn_univ.mp
    ((Complex.differentiableOn_dslope Filter.univ_mem).mpr hd.differentiableOn)
  have hall (w : ℂ) : ‖dslope f 0 w‖ ≤ 4 * (C + 1) := by
    have hw : w ∈ closure ({0}ᶜ : Set ℂ) := by rw [closure_compl_singleton]; trivial
    exact ContinuousWithinAt.closure_le hw hs.continuous.norm.continuousWithinAt
      continuousWithinAt_const hb
  refine ⟨by simpa using hall 0, fun w => ?_⟩
  have he := sub_smul_dslope f 0 w
  rw [sub_zero, smul_eq_mul, constant_of_bound hs hall w, dslope_same] at he
  rw [he]; ring

/-- A one-sided bound on the real part removes all mixed dependence on the
second source. The cost in the first source can be any finite function. -/
theorem decouple (B : ℂ → ℂ → ℂ) (hz : ∀ w, Differentiable ℂ (fun z => B z w))
    (hw : ∀ z, Differentiable ℂ (B z)) {A : ℂ → ℝ} {C : ℝ} (hc : 0 ≤ C)
    (hg : ∀ z w, (B z w).re ≤ A z + C * ‖w‖) (z w : ℂ) :
    B z w = B z 0 + w * deriv (B 0) 0 := by
  have h (u : ℂ) := affine (hw u) hc (hg u)
  have hs : (fun u => deriv (B u) 0) = fun u => B u 1 - B u 0 := by
    ext u : 1
    rw [(h u).2 1]; ring
  have hd : Differentiable ℂ (fun u => deriv (B u) 0) := by
    rw [hs]
    exact (hz 1).sub (hz 0)
  rw [(h z).2 w, show deriv (B z) 0 = deriv (B 0) 0 from
    constant_of_bound hd (fun u => (h u).1) z]

/-- Continue the identity for real rotations to exponential momentum tilts. -/
theorem shear (G : ℂ → ℂ → ℂ → ℂ) (c : ℝ)
    (hu : ∀ z, AnalyticOnNhd ℂ (fun h => G (-h) z 0) Set.univ)
    (hv : ∀ z, AnalyticOnNhd ℂ (fun h => G h z (c * z * h)) Set.univ)
    (hs : ∀ (h : ℝ) (z : ℂ), G (-(h : ℂ)) z 0 = G h z (c * z * h)) (l u : ℝ) :
    G (-(l * I)) (u * I) 0 = G (l * I) (u * I) (↑(-(c * u * l) : ℝ)) := by
  have ht : Tendsto ofReal (𝓝[≠] (0 : ℝ)) (𝓝[≠] (0 : ℂ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · simpa using (continuous_ofReal.tendsto 0).mono_left
        (nhdsWithin_le_nhds (s := ({0}ᶜ : Set ℝ)))
    · filter_upwards [self_mem_nhdsWithin] with x hx
      exact ofReal_ne_zero.mpr hx
  have he := (hu (u * I)).eq_of_frequently_eq (hv (u * I))
    (ht.frequently (Eventually.of_forall (fun t => hs t (u * I))).frequently)
  have he' : G (-(l * I)) (u * I) 0 = G (l * I) (u * I) (c * (u * I) * (l * I)) :=
    congrFun he (l * I)
  rw [he', ofReal_neg, ofReal_mul, ofReal_mul]
  congr 1
  calc
    _ = ↑c * ↑u * ↑l * (I * I) := by ring
    _ = _ := by rw [I_mul_I]; ring

/-- A nonzero coupling between a real tilt and an unbounded imaginary
source cannot be charged at a uniform linear rate in the tilt. -/
theorem mixed_zero {a D : ℝ} {M : ℝ → ℝ}
    (h : ∀ u l : ℝ, a * u * l ≤ M u + D * |l|) : a = 0 := by
  by_contra ha
  let u := (D + 1) / a
  let l := |M u| + 1
  have hu : a * u = D + 1 := by unfold u; field_simp
  have hl : 0 < l := by unfold l; positivity
  have he := h u l
  rw [hu, abs_of_pos hl] at he
  have hl' : M u < l := by unfold l; linarith [le_abs_self (M u)]
  nlinarith

/-- A tilted lower bound from one row and a bound on the unperturbed
slow source, with any finite cost in the other variable, suffice. -/
theorem response (B : ℂ → ℂ → ℂ) (G : ℂ → ℂ → ℂ → ℂ) {c : ℝ} (hc : c ≠ 0)
    (hz : ∀ w, Differentiable ℂ (fun z => B z w))
    (hw : ∀ z, Differentiable ℂ (B z)) {A : ℂ → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hg : ∀ z w, (B z w).re ≤ A z + C * ‖w‖)
    (hu : ∀ z, AnalyticOnNhd ℂ (fun h => G (-h) z 0) Set.univ)
    (hv : ∀ z, AnalyticOnNhd ℂ (fun h => G h z (c * z * h)) Set.univ)
    (hs : ∀ (h : ℝ) (z : ℂ), G (-(h : ℂ)) z 0 = G h z (c * z * h))
    {D : ℝ} {M : ℝ → ℝ}
    (ht : ∀ u l : ℝ, ‖G (-(l * I)) (u * I) 0‖ ≤ Real.exp (M u + D * |l|))
    (hl : ∀ u l w : ℝ, Real.exp (B (u * I) w).re ≤ ‖G (l * I) (u * I) w‖) :
    (deriv (B 0) 0).re = 0 := by
  have ha : -c * (deriv (B 0) 0).re = 0 := by
    apply mixed_zero (D := D) (M := fun u => M u - (B (u * I) 0).re)
    intro u l
    have H := ht u l
    rw [shear G c hu hv hs l u] at H
    have he := Real.exp_le_exp.mp ((hl u l (-(c * u * l))).trans H)
    rw [decouple B hz hw hC hg] at he
    simp only [add_re, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero] at he
    linarith
  exact (mul_eq_zero.mp ha).resolve_left (neg_ne_zero.mpr hc)

end Mettapedia.Analysis.ThermalShear
