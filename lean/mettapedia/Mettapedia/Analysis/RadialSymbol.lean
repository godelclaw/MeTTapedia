import Mettapedia.Analysis.LogarithmicShell
import Mathlib.Analysis.Convex.Measure
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ContDiff.RCLike

/-!
# Critical Fourier symbols on a half-open Brillouin cube

A smooth extension in radius and direction is sufficient for the
paired-grid logarithmic limit. Only the extension on the physical
rays up to the boundary of the cube has to be regular.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Metric Filter Topology
namespace Mettapedia.Analysis.LatticeQuadrature

variable {ι : Type*} [Fintype ι]
local notation "E" => Space ι
local notation "Σ₁" => sphere (0 : E) 1

/-- Side one, with a unique representative of each frequency modulo integers. -/
def zone (ι : Type*) [Fintype ι] : Set (Space ι) :=
  {x | ∀ i, x i ∈ Ico (-1/2:ℝ) (1/2)}

def band (ι : Type*) [Fintype ι] : Set (ℝ × Space ι) :=
  {z | 0 ≤ z.1 ∧ ‖z.2‖ = 1 ∧ ∀ i, |z.1 * z.2 i| ≤ 1/2}

lemma convex_zone : Convex ℝ (zone ι) := by
  intro x hx y hy a b ha hb hab i
  exact convex_Ico (𝕜 := ℝ) (-1/2:ℝ) (1/2) (hx i) (hy i) ha hb hab

lemma norm_bound {x : E} (h : ∀ i, |x i| ≤ 1/2) :
    ‖x‖ ≤ Real.sqrt (Fintype.card ι) := by
  rw [EuclideanSpace.norm_eq]
  apply Real.sqrt_le_sqrt
  calc
    _ ≤ ∑ _i : ι, (1:ℝ) := by
      apply Finset.sum_le_sum
      intro i _
      rw [Real.norm_eq_abs]
      exact pow_le_one₀ (abs_nonneg _) ((h i).trans (by norm_num))
    _ = _ := by simp

lemma isCompact_band : IsCompact (band ι) := by
  have hc : IsClosed (band ι) := by
    simp only [band, ofPred_and, ofPred_forall]
    exact (isClosed_le continuous_const continuous_fst).inter
      ((isClosed_eq continuous_snd.norm continuous_const).inter
        (isClosed_iInter fun i => isClosed_le
          (continuous_fst.mul ((PiLp.continuous_apply 2 (fun _ : ι => ℝ) i).comp continuous_snd)).abs
          continuous_const))
  refine (isCompact_Icc.prod (isCompact_sphere (0 : E) 1)).of_isClosed_subset hc
    (s := Icc (0:ℝ) (Real.sqrt (Fintype.card ι)) ×ˢ Σ₁) ?_
  rintro ⟨r,u⟩ ⟨hr, hu, hb⟩
  refine ⟨⟨hr, ?_⟩, mem_sphere_zero_iff_norm.mpr hu⟩
  have h := norm_bound (x := r • u) hb
  simpa only [norm_smul, Real.norm_of_nonneg hr, hu, mul_one] using h

lemma zone_bound {x : E} (hx : x ∈ zone ι) : ∀ i, |x i| ≤ 1/2 := by
  intro i
  obtain ⟨hl, hr⟩ := hx i
  exact abs_le.mpr ⟨by linarith, hr.le⟩

lemma zone_of_norm {x : E} (hx : ‖x‖ < 1/2) : x ∈ zone ι := by
  intro i
  have h := (PiLp.norm_apply_le x i).trans_lt hx
  rw [Real.norm_eq_abs] at h
  exact ⟨by linarith [(abs_lt.mp h).1], (abs_lt.mp h).2⟩

def polar (x : E) : ℝ × E := (‖x‖, ‖x‖⁻¹ • x)

lemma polar_mem {x : E} (hx : x ∈ zone ι) (hn : x ≠ 0) : polar x ∈ band ι := by
  refine ⟨norm_nonneg _, by simp [polar, norm_smul, hn], fun i => ?_⟩
  change |‖x‖ * (‖x‖⁻¹ * x i)| ≤ 1/2
  rw [mul_inv_cancel_left₀ (norm_ne_zero_iff.mpr hn)]
  exact zone_bound hx i

lemma continuousAt_polar {x : E} (hn : x ≠ 0) : ContinuousAt polar x := by
  have h : ContinuousAt (fun x : E => ‖x‖) x := continuous_norm.continuousAt
  exact h.prodMk ((h.inv₀ (norm_ne_zero_iff.mpr hn)).smul continuousAt_id)

/-- A sampled radial symbol with the zero cell omitted. -/
def unfolded (W : ℝ × E → ℝ) (x : E) :=
  (zone ι).indicator (fun y => W (polar y) / ‖y‖ ^ Fintype.card ι) x

lemma uniform_radial {W : ℝ × E → ℝ} (hw : ∀ z ∈ band ι, ContDiffAt ℝ 1 W z) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z ∈ band ι, ‖W z - W (0,z.2)‖ ≤ C * z.1 := by
  obtain ⟨C,hC⟩ := (isCompact_band (ι := ι)).exists_bound_of_continuousOn
    (f := fderiv ℝ W) (fun z hz =>
      ((hw z hz).continuousAt_fderiv one_ne_zero).continuousWithinAt)
  refine ⟨max C 0, le_max_right _ _, ?_⟩
  rintro ⟨r,u⟩ hz
  have hr : 0 ≤ r := hz.1
  let S := Icc 0 r ×ˢ ({u} : Set E)
  have hs : S ⊆ band ι := by
    rintro ⟨s,v⟩ ⟨⟨hs,hsr⟩,hv⟩
    obtain rfl : v = u := hv
    refine ⟨hs,hz.2.1,fun i => ?_⟩
    refine le_trans ?_ (hz.2.2 i)
    simp only [abs_mul, abs_of_nonneg hs, abs_of_nonneg hr]
    exact mul_le_mul_of_nonneg_right hsr (abs_nonneg _)
  have hv : Convex ℝ S := (convex_Icc 0 r).prod (convex_singleton u)
  have hh := hv.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ)
    (fun z hz => (hw z (hs hz)).differentiableAt one_ne_zero)
    (fun z hz => (hC z (hs hz)).trans (le_max_left C 0))
    (show (0, u) ∈ S from ⟨left_mem_Icc.mpr hr,rfl⟩)
    (show (r, u) ∈ S from ⟨right_mem_Icc.mpr hr,rfl⟩)
  simpa [Prod.norm_def, Real.norm_eq_abs, abs_of_nonneg hr, max_eq_left hr] using hh

variable [Nonempty ι]

lemma unfolded_continuous {W : ℝ × E → ℝ} (hw : ∀ z ∈ band ι, ContinuousAt W z) :
    ∀ᵐ x, ContinuousAt (unfolded W) x := by
  have he : ∀ᵐ x : E, x ∉ frontier (zone ι) := by
    rw [ae_iff]
    simpa using convex_zone.addHaar_frontier (volume : Measure E)
  filter_upwards [he, ae_ne_radius (ι := ι) 0] with x hx hn
  by_cases h : x ∈ closure (zone ι)
  · have hi : x ∈ interior (zone ι) := by_contra fun hh => hx ⟨h,hh⟩
    have hu := polar_mem (interior_subset hi) (norm_ne_zero_iff.mp hn)
    refine (((hw _ hu).comp (continuousAt_polar (norm_ne_zero_iff.mp hn))).div
      (continuous_norm.continuousAt.pow (Fintype.card ι)) (pow_ne_zero _ hn)).congr ?_
    filter_upwards [mem_interior_iff_mem_nhds.mp hi] with y hy
    exact (indicator_of_mem hy _).symm
  · apply (continuousAt_const (y := (0 : ℝ))).congr
    filter_upwards [isClosed_closure.isOpen_compl.mem_nhds h] with y hy
    exact (indicator_of_notMem (fun hh => hy (subset_closure hh)) _).symm

theorem radial_remainder {W : ℝ × E → ℝ} (hw : ∀ z ∈ band ι, ContDiffAt ℝ 1 W z)
    (f : C(Σ₁, ℝ)) (hf : ∀ u : Σ₁, W (0,u) = f u) :
    Admissible (unfolded W - cutoff f (1/2)) := by
  obtain ⟨C,hC,hc⟩ := uniform_radial hw
  have hd : 0 < Fintype.card ι := Fintype.card_pos
  have h0 : (unfolded W - cutoff f (1/2)) 0 = 0 := by
    simp [unfolded, cutoff, indicator, angular_zero, hd.ne']
  refine ⟨h0, C + 2 * ‖f‖, Real.sqrt (Fintype.card ι) + 1, by positivity, ?_⟩
  intro x hx
  have hn : x ≠ 0 := by rintro rfl; exact hx h0
  have hp := norm_pos_iff.mpr hn
  have hm : x ∈ zone ι := by
    by_contra hm
    apply hx
    rw [Pi.sub_apply, unfolded, indicator_of_notMem hm, cutoff, ite_eq_right (mt zone_of_norm hm),
      sub_zero]
  have ht := polar_mem hm hn
  refine ⟨(norm_bound (zone_bound hm)).trans_lt (lt_add_one _), ?_⟩
  have he : angular f x = W (0, (polar x).2) := by
    rw [angular, dite_eq_left hn, ← hf]
    rfl
  have hl : ‖W (polar x) - angular f x‖ ≤ C * ‖x‖ := he ▸ hc _ ht
  have hu : ‖angular f x‖ ≤ ‖f‖ := by
    rw [angular, dite_eq_left hn]
    exact f.norm_coe_le_norm _
  rw [Pi.sub_apply, unfolded, indicator_of_mem hm, cutoff]
  let r := if ‖x‖ < 1/2 then angular f x else 0
  have hb : ‖W (polar x) - r‖ ≤ (C + 2 * ‖f‖) * ‖x‖ := by
    unfold r
    split
    · exact hl.trans (by gcongr; exact le_add_of_nonneg_right (by positivity))
    · rename_i h
      rw [sub_zero]
      exact (norm_le_norm_sub_add (W (polar x)) (angular f x)).trans (by
        nlinarith [not_lt.mp h, norm_nonneg f])
  rw [show (if ‖x‖ < 1/2 then angular f x / ‖x‖ ^ Fintype.card ι else 0) =
      r / ‖x‖ ^ Fintype.card ι by unfold r; split <;> simp,
    ← sub_div, norm_div, Real.norm_of_nonneg (by positivity : 0 ≤ ‖x‖ ^ Fintype.card ι)]
  have hid : ‖x‖ ^ Fintype.card ι = ‖x‖ ^ (Fintype.card ι - 1) * ‖x‖ := by
    rw [← pow_succ, Nat.sub_add_cancel hd]
  rw [hid]
  field_simp
  rwa [mul_comm (‖x‖)]

theorem radial_difference {W : ℝ × E → ℝ} (hw : ∀ z ∈ band ι, ContDiffAt ℝ 1 W z)
    (f : C(Σ₁, ℝ)) (hf : ∀ u : Σ₁, W (0,u) = f u) {b : ℕ} (hb : 0 < b) :
    Tendsto (fun n => meshSum (b * n) (unfolded W) - meshSum n (unfolded W)) atTop
      (𝓝 ((∫ u, f u ∂(volume : Measure E).toSphere) * Real.log b)) := by
  have hc : ∀ᵐ x, ContinuousAt (unfolded W - cutoff f (1/2)) x := by
    filter_upwards [unfolded_continuous (fun z hz => (hw z hz).continuousAt),
      ae_ne_radius (ι := ι) 0, ae_ne_radius (1/2)] with x he hn hh
    exact he.sub (continuousAt_cutoff f (norm_ne_zero_iff.mp hn) hh)
  have h := tendsto_mesh_difference (a := 1/2) f (radial_remainder hw f hf) hc (by norm_num) hb
  rw [show cutoff f (1/2) + (unfolded W - cutoff f (1/2)) = unfolded W by abel] at h
  exact h

end Mettapedia.Analysis.LatticeQuadrature
