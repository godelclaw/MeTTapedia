import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Analysis.Complex.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral

/-!
# Continuation along scaled analytic disks

A function analytic near every boundary of a family of homothetic disks
determines a holomorphic continuation of its values at the centers from
scale zero. A uniform bound on the boundary values passes to the continuation.
Only the disk at small scale has to lie inside the given domain.

The application to three tubes gives the continuation along each ray in
the open Euclidean unit disk from two transverse component bounds.
-/

noncomputable section
set_option autoImplicit false

open Complex Metric Set Filter Real
open scoped Topology

namespace Mettapedia.Analysis.DiskContinuation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {S : Set E}
  {F : E → ℂ} {g : ℂ → E}

/-- Radial extension by a boundary mean. -/
def extension (F : E → ℂ) (g : ℂ → E) (t : ℂ) : ℂ :=
  circleAverage (fun z => F (t • g z)) 0 1

private lemma uniform {K : Set ℂ} {t : ℂ} (hK : IsCompact K)
    (hg : ContinuousOn g K) (hS : IsOpen S)
    (ht : ∀ z ∈ K, t • g z ∈ S) :
    ∀ᶠ u in 𝓝 t, ∀ z ∈ K, u • g z ∈ S := by
  obtain ⟨U, V, hU, -, htU, hV, h⟩ :=
    generalized_tube_lemma (isCompact_singleton (x := t)) (hK.image_of_continuousOn hg)
      (hS.preimage (show Continuous (fun p : ℂ × E => p.1 • p.2) by fun_prop))
      (by
        rintro ⟨u, w⟩ ⟨hu, z, hz, rfl⟩
        obtain rfl : u = t := hu
        exact ht z hz)
  filter_upwards [hU.mem_nhds (htU rfl)] with u hu z hz
  exact h (a := (u, g z)) ⟨hu, hV ⟨z, hz, rfl⟩⟩

private lemma mean_diff {t : ℂ} (hg : ContinuousOn g (sphere 0 1))
    (hS : IsOpen S) (hF : AnalyticOnNhd ℂ F S)
    (ht : ∀ z ∈ sphere (0 : ℂ) 1, t • g z ∈ S) :
    DifferentiableAt ℂ (extension F g) t := by
  obtain ⟨r, hr, h⟩ := nhds_basis_closedBall.mem_iff.mp
    (uniform (isCompact_sphere _ _) hg hS ht)
  let X : ℝ → E := fun θ => g (circleMap 0 1 θ)
  have hc : Continuous X :=
    hg.comp_continuous (continuous_circleMap _ _) (circleMap_mem_sphere _ zero_le_one)
  have hin (u : ℂ) (hu : u ∈ closedBall t r) (θ : ℝ) : u • X θ ∈ S :=
    h hu _ (circleMap_mem_sphere _ zero_le_one _)
  let G : ℂ → ℝ → ℂ := fun u θ => F (u • X θ)
  let G' : ℂ → ℝ → ℂ := fun u θ => fderiv ℂ F (u • X θ) (X θ)
  have hcG (u : ℂ) (hu : u ∈ closedBall t r) : Continuous (G u) := by
    refine continuous_iff_continuousAt.mpr fun θ => ?_
    exact (hF _ (hin u hu θ)).continuousAt.comp (f := fun θ => u • X θ)
      ((continuous_const.smul hc).continuousAt)
  have hcG' (u : ℂ) (hu : u ∈ closedBall t r) : Continuous (G' u) := by
    refine continuous_iff_continuousAt.mpr fun θ => ?_
    exact ((hF _ (hin u hu θ)).fderiv.continuousAt.comp (f := fun θ => u • X θ)
      ((continuous_const.smul hc).continuousAt)).clm_apply hc.continuousAt
  have hc2 : ContinuousOn (fun p : ℂ × ℝ => G' p.1 p.2)
      (closedBall t r ×ˢ uIcc 0 (2 * π)) := by
    intro p hp
    have HX := hc.comp continuous_snd (X := ℂ × ℝ)
    exact (((hF _ (hin _ hp.1 p.2)).fderiv.continuousAt.comp
      (f := fun p : ℂ × ℝ => p.1 • X p.2)
      ((continuous_fst.smul HX).continuousAt)).clm_apply HX.continuousAt).continuousWithinAt
  obtain ⟨M, hM⟩ := ((isCompact_closedBall _ _).prod isCompact_uIcc).exists_bound_of_continuousOn hc2
  have he := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := MeasureTheory.volume) (F := G) (F' := G') (a := 0) (b := 2 * π)
    (bound := fun _ => M) (closedBall_mem_nhds t hr)
    (by filter_upwards [closedBall_mem_nhds t hr] with u hu using
          (hcG u hu).aestronglyMeasurable)
    ((hcG t (mem_closedBall_self hr.le)).intervalIntegrable _ _)
    (hcG' t (mem_closedBall_self hr.le)).aestronglyMeasurable
    (by
      filter_upwards with θ hθ u hu
      exact hM (u, θ) ⟨hu, uIoc_subset_uIcc hθ⟩)
    intervalIntegrable_const
    (by
      filter_upwards with θ _ u hu
      have hX : HasDerivAt (fun v : ℂ => v • X θ) (X θ) u := by
        simpa using (hasDerivAt_id' u).smul_const (X θ)
      exact (hF _ (hin u hu θ)).differentiableAt.hasFDerivAt.comp_hasDerivAt u hX)
  exact (he.2.const_smul (2 * π)⁻¹).differentiableAt

/-- Analyticity at a scale only requires a neighborhood of the disk boundary. -/
theorem analytic {t : ℂ} (hg : ContinuousOn g (sphere 0 1))
    (hS : IsOpen S) (hF : AnalyticOnNhd ℂ F S)
    (ht : ∀ z ∈ sphere (0 : ℂ) 1, t • g z ∈ S) :
    AnalyticAt ℂ (extension F g) t := by
  obtain ⟨r, hr, h⟩ := Metric.mem_nhds_iff.mp
    (uniform (isCompact_sphere _ _) hg hS ht)
  exact DifferentiableOn.analyticAt (fun u hu =>
    (mean_diff hg hS hF (h hu)).differentiableWithinAt) (ball_mem_nhds _ hr)

/-- The upper bound on the boundary is inherited with constant one. -/
theorem bound {t : ℂ} {M : ℝ} (h : ∀ z ∈ sphere (0 : ℂ) 1, ‖F (t • g z)‖ ≤ M) :
    ‖extension F g t‖ ≤ M := by
  rw [extension, circleAverage_def, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr two_pi_pos)]
  apply (mul_le_mul_of_nonneg_left (intervalIntegral.norm_integral_le_of_norm_le_const
    (C := M) (by intro θ _; exact h _ (circleMap_mem_sphere _ zero_le_one θ)))
    (inv_pos.mpr two_pi_pos).le).trans
  rw [sub_zero, abs_of_pos two_pi_pos, mul_comm M, inv_mul_cancel_left₀ two_pi_pos.ne']

/-- The extension agrees with the center evaluation as a germ at the origin. -/
theorem germ (hg : DifferentiableOn ℂ g (closedBall 0 1))
    (hS : IsOpen S) (hF : AnalyticOnNhd ℂ F S) (h0 : (0 : E) ∈ S) :
    extension F g =ᶠ[𝓝 0] (fun u => F (u • g 0)) := by
  have ht : ∀ z ∈ closedBall (0 : ℂ) 1, (0 : ℂ) • g z ∈ S := by
    intro z _
    rwa [zero_smul]
  filter_upwards [uniform (isCompact_closedBall _ _) hg.continuousOn hS ht] with u hu
  have hf : DifferentiableOn ℂ (fun z => F (u • g z)) (closedBall 0 1) :=
    hF.differentiableOn.comp (hg.const_smul u) (fun z hz => hu z hz)
  apply DiffContOnCl.circleAverage
  rw [abs_one]
  exact hf.diffContOnCl_ball Subset.rfl


open scoped ComplexConjugate

/-- In coordinates u = s + r and v = s - r the two outer tubes impose
the same strict sign on the imaginary parts of u and v, with margin ε. -/
def tubes (ε : ℝ) : Set (ℂ × ℂ) :=
  {p | |(p.1 + p.2).re| + |(p.1 - p.2).im| < 2 ∨
    (ε < p.1.im ∧ ε < p.2.im) ∨ (p.1.im < -ε ∧ p.2.im < -ε)}

private def arc (k : ℝ) (w z : ℂ) : ℂ :=
  k * (w - k*z) / (k - w*z)

private def disk (k : ℝ) (w z : ℂ) : ℂ × ℂ :=
  (arc k w z, arc k (conj w) z)

variable {k : ℝ} {w z : ℂ}

private lemma nz (hk : ‖w‖ < k) (hz : ‖z‖ ≤ 1) :
    (k : ℂ) - w*z ≠ 0 := by
  refine sub_ne_zero.mpr (ne_of_apply_ne norm ?_)
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos ((norm_nonneg w).trans_lt hk), norm_mul]
  exact ((mul_le_of_le_one_right (norm_nonneg w) hz).trans_lt hk).ne'

private lemma regular (hk : ‖w‖ < k) :
    DifferentiableOn ℂ (disk k w) (closedBall 0 1) := by
  have aux {a : ℂ} (ha : ‖a‖ < k) :
      DifferentiableOn ℂ (arc k a) (closedBall 0 1) := by
    intro z hz
    have h := nz ha (show ‖z‖ ≤ 1 by simpa using hz)
    unfold arc
    fun_prop (disch := assumption)
  exact (aux hk).prodMk (aux (a := conj w) (by simpa using hk))

private lemma center (hk : ‖w‖ < k) : disk k w 0 = (w, conj w) := by
  have h : (k : ℂ) ≠ 0 := ofReal_ne_zero.mpr ((norm_nonneg w).trans_lt hk).ne'
  simp [disk, arc, mul_div_cancel_left₀, h]

private lemma endpoint (hk : ‖w‖ < k) (hz : ‖z‖ = 1) (hi : z.im = 0) :
    arc k w z = -k*z := by
  have h : z.re * z.re = 1 := by
    have hx := normSq_eq_norm_sq z
    rw [normSq_apply, hz, hi] at hx
    simpa using hx
  have he : z*z = 1 := by
    apply Complex.ext <;> simp [hi, h]
  rw [arc, div_eq_iff (nz hk hz.le)]
  linear_combination -(k : ℂ) * w * he

private lemma arc_im (hz : ‖z‖ = 1) :
    (arc k w z).im = k * (‖w‖^2 - k^2) * z.im / normSq ((k : ℂ) - w*z) := by
  have hx := normSq_eq_norm_sq z
  rw [normSq_apply, hz, one_pow] at hx
  rw [arc, div_im, ← sub_div, ← normSq_eq_norm_sq, normSq_apply w]
  congr 1
  simp only [mul_im, mul_re, sub_re, sub_im, ofReal_re, ofReal_im]
  linear_combination -k^2 * w.im * hx

private lemma sign (hk : ‖w‖ < k) (hz : ‖z‖ = 1) (hi : z.im ≠ 0) :
    (arc k w z).im * z.im < 0 := by
  have hp := (norm_nonneg w).trans_lt hk
  rw [arc_im hz, div_mul_eq_mul_div, mul_assoc]
  exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos
    (mul_neg_of_pos_of_neg hp (sub_neg.mpr (sq_lt_sq' (by linarith [norm_nonneg w]) hk)))
    (mul_self_pos.mpr hi)) (normSq_pos.mpr (nz hk hz.le))

private lemma boundary (hk : ‖w‖ < k) (hk' : k < 1) (hz : ‖z‖ = 1)
    {t : ℝ} (ht : t ∈ Icc 0 1) : (t : ℂ) • disk k w z ∈ tubes 0 := by
  have hk₁ : ‖conj w‖ < k := by simpa using hk
  by_cases h : t = 0
  · subst t
    simp [tubes]
  have hp := lt_of_le_of_ne ht.1 (Ne.symm h)
  by_cases hi : z.im = 0
  · left
    simp only [disk, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, endpoint hk hz hi,
      endpoint hk₁ hz hi, sub_self, zero_im, abs_zero, add_zero, add_re]
    have hlt : ‖(t : ℂ) * (-(k : ℂ) * z)‖ < 1 := by
      simp only [norm_mul, norm_neg, norm_real, Real.norm_eq_abs, abs_of_pos hp,
        abs_of_pos ((norm_nonneg w).trans_lt hk), hz, mul_one]
      exact (mul_le_of_le_one_left ((norm_nonneg w).trans hk.le) ht.2).trans_lt hk'
    have hlt' := (abs_re_le_norm _).trans_lt hlt
    rw [abs_lt] at hlt' ⊢
    constructor <;> linarith
  right
  have h₁ := sign hk hz hi
  have h₂ := sign hk₁ hz hi
  simp only [disk, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
    mul_im, ofReal_im, ofReal_re, zero_mul, add_zero, neg_zero]
  rcases lt_or_gt_of_ne hi with hn | hn
  · exact Or.inl ⟨mul_pos hp (pos_of_mul_neg_left h₁ hn.le),
      mul_pos hp (pos_of_mul_neg_left h₂ hn.le)⟩
  · exact Or.inr ⟨mul_neg_of_pos_of_neg hp (neg_of_mul_neg_left h₁ hn.le),
      mul_neg_of_pos_of_neg hp (neg_of_mul_neg_left h₂ hn.le)⟩

private lemma open_tubes {A : Type*} [TopologicalSpace A] {f : A → ℝ} {g : A → ℂ × ℂ}
    (hf : Continuous f) (hg : Continuous g) :
    IsOpen {a | g a ∈ tubes (f a)} := by
  simp only [tubes, Set.mem_setOf_eq]
  simp only [ofPred_or, ofPred_and]
  refine IsOpen.union ?_ ?_
  · apply isOpen_lt <;> fun_prop
  apply IsOpen.union <;> apply IsOpen.inter <;> apply isOpen_lt <;> fun_prop

private lemma margin (hk : ‖w‖ < k) (hk' : k < 1) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ t ∈ Icc (0 : ℝ) 1, ∀ z ∈ sphere (0 : ℂ) 1,
      (t : ℂ) • disk k w z ∈ tubes ε := by
  have hc := (regular hk).continuousOn.mono sphere_subset_closedBall
  have hu : IsOpen {p : ℝ × ℝ × (ℂ × ℂ) | (p.2.1 : ℂ) • p.2.2 ∈ tubes p.1} :=
    open_tubes (f := Prod.fst) (g := fun p : ℝ × ℝ × ℂ × ℂ => (p.2.1 : ℂ) • p.2.2)
      continuous_fst (by fun_prop)
  obtain ⟨U, V, hU, -, h₀, hV, h⟩ :=
    generalized_tube_lemma (isCompact_singleton (x := (0 : ℝ)))
      ((isCompact_Icc (a := (0 : ℝ)) (b := 1)).prod
        ((isCompact_sphere _ _).image_of_continuousOn hc)) hu
      (by
        rintro ⟨ε, t, p⟩ ⟨he, ht, z, hz, rfl⟩
        obtain rfl : ε = 0 := he
        exact boundary hk hk' (by simpa using hz) ht)
  obtain ⟨ε, hε, hεU⟩ := nhds_basis_closedBall.mem_iff.mp (hU.mem_nhds (h₀ rfl))
  have he : ε ∈ U := hεU (by simpa using (abs_of_pos hε).le)
  exact ⟨ε, hε, fun t ht z hz =>
    h (a := (ε, t, disk k w z)) ⟨he, hV ⟨ht, z, hz, rfl⟩⟩⟩

/-- Bounded continuation in the direction (w, conjugate w) in light coordinates.
The margin is fixed before the function and before its bound. The germ is
continued on a complex neighborhood of the entire real unit segment. -/
theorem along (hw : ‖w‖ < 1) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ (F : ℂ × ℂ → ℂ) (M : ℝ),
      AnalyticOnNhd ℂ F (tubes ε) → (∀ p ∈ tubes ε, ‖F p‖ ≤ M) →
      ∃ G : ℂ → ℂ, G =ᶠ[𝓝 0] (fun u => F (u • (w, conj w))) ∧
        ∀ t ∈ Icc (0 : ℝ) 1, AnalyticAt ℂ G (t : ℂ) ∧ ‖G (t : ℂ)‖ ≤ M := by
  obtain ⟨k, hk, hk'⟩ := exists_between hw
  obtain ⟨ε, hε, h⟩ := margin hk hk'
  have hu : IsOpen (tubes ε) :=
    open_tubes (f := fun _ => ε) (g := id) continuous_const continuous_id
  refine ⟨ε, hε, fun F M hF hM => ⟨extension F (disk k w), ?_, fun t ht => ⟨?_, ?_⟩⟩⟩
  · have h₀ : (0 : ℂ × ℂ) ∈ tubes ε := by simp [tubes]
    simpa only [center hk] using germ (regular hk) hu hF h₀
  · exact analytic ((regular hk).continuousOn.mono sphere_subset_closedBall) hu hF (h t ht)
  · exact bound fun z hz => hM _ (h t ht z hz)

end Mettapedia.Analysis.DiskContinuation
