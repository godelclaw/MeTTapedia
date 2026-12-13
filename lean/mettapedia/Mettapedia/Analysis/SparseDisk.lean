module

public import Mettapedia.Analysis.DiskHarnack
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# A center estimate from the length of a superlevel set

A scalar harmonic function bounded above by `M` on the boundary of a disk
has a quantitative deficit at its center when a slice spends little time
above a lower level. The slice can be any map `γ` with `‖γ x - c‖ ≤ |x|`
inside the parameter interval. In particular it can be any unit-speed
diameter. The estimate uses the actual upper bound on the length fraction,
without a loss from shrinking to an interior subdisk.
-/

public section

open Filter InnerProductSpace MeasureTheory Metric Set
open scoped Topology

namespace Mettapedia.Analysis

/-- A set occupying at most a fraction `δ` of the interval cannot cover
any concentric open subinterval of relative radius `ρ > δ`. -/
theorem exists_le_of_superlevel_volume_le {f : ℝ → ℝ} {a r δ ρ : ℝ}
    (hr : 0 < r) (hδ : 0 ≤ δ) (hρ : δ < ρ) (hρ' : ρ ≤ 1)
    (hs : volume {x | x ∈ Ioo (-r) r ∧ a < f x} ≤ ENNReal.ofReal (2 * r * δ)) :
    ∃ x ∈ Ioo (-(ρ * r)) (ρ * r), f x ≤ a := by
  by_contra h
  have hsub : Ioo (-(ρ * r)) (ρ * r) ⊆ {x | x ∈ Ioo (-r) r ∧ a < f x} := by
    intro x hx
    have hle := mul_le_of_le_one_left hr.le hρ'
    exact ⟨⟨lt_of_le_of_lt (neg_le_neg hle) hx.1, hx.2.trans_le hle⟩,
      lt_of_not_ge fun hf => h ⟨x, hx, hf⟩⟩
  have hm := (measure_mono hsub).trans hs
  rw [Real.volume_Ioo, ENNReal.ofReal_le_ofReal_iff (by positivity)] at hm
  linarith only [hm, mul_lt_mul_of_pos_right hρ hr]

/-- A sparse superlevel set forces a deficit at the center. Only an upper
bound on the boundary is needed. No measurability of `γ` is required. -/
theorem harmonic_center_deficit_of_sparse {f : ℂ → ℝ} {γ : ℝ → ℂ} {c : ℂ} {a M r δ : ℝ}
    (hr : 0 < r) (hδ : 0 ≤ δ) (hδ' : δ < 1)
    (hf : HarmonicContOnCl f (ball c r)) (hb : ∀ w ∈ sphere c r, f w ≤ M)
    (hγ : ∀ x ∈ Ioo (-r) r, ‖γ x - c‖ ≤ |x|)
    (hs : volume {x | x ∈ Ioo (-r) r ∧ a < f (γ x)} ≤ ENNReal.ofReal (2 * r * δ)) :
    (1 - δ) * (M - a) ≤ (1 + δ) * (M - f c) := by
  have ht : Tendsto id (𝓝[>] δ) (𝓝 δ) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  refine le_of_tendsto_of_tendsto
    ((tendsto_const_nhds.sub ht).mul tendsto_const_nhds)
    ((tendsto_const_nhds.add ht).mul tendsto_const_nhds) ?_
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hδ')] with ρ hρ hρ'
  change δ < ρ at hρ
  change ρ < 1 at hρ'
  obtain ⟨x, hx, hl⟩ := exists_le_of_superlevel_volume_le (f := f ∘ γ) hr hδ hρ hρ'.le hs
  have hxr := (abs_lt.mpr hx).trans (mul_lt_of_lt_one_left hr hρ')
  have hz := (hγ x (abs_lt.mp hxr)).trans (abs_lt.mpr hx).le
  exact (mul_le_mul_of_nonneg_left (sub_le_sub_left hl M) (sub_nonneg.mpr hρ'.le)).trans
    (harmonic_le_mul_center_of_norm_le hr hρ' (hf.const_sub M)
      (fun w hw => sub_nonneg.mpr (hb w hw)) hz)

end Mettapedia.Analysis
