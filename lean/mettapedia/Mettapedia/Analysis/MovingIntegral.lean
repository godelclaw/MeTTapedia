import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# A moving endpoint for a continuously varying integral

The contribution of a boundary moving with the parameter needs only
continuity of the integrand in its second variable. Separate it as an
average times a vanishing displacement before taking a derivative.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology

namespace Mettapedia.Analysis.MovingIntegral

variable {F V : ℝ → ℝ → ℝ} {s : ℝ → ℝ} {x s' : ℝ}

private theorem slice (hc : Continuous F.uncurry) (x : ℝ) : Continuous (F x) :=
  hc.comp (continuous_const.prodMk continuous_id)

theorem fixed (hc : Continuous F.uncurry) (hv : Continuous V.uncurry)
    (hd : ∀ u v, HasDerivAt (fun z => F z v) (V u v) u) (x a b : ℝ) :
    HasDerivAt (fun z => ∫ t in a..b, F z t) (∫ t in a..b, V x t) x := by
  obtain ⟨C,hC⟩ := ((isCompact_Icc (a := x-1) (b := x+1)).prod
    (isCompact_uIcc (a := a) (b := b))).exists_bound_of_continuousOn hv.continuousOn
  have hn : Icc (x-1) (x+1) ∈ 𝓝 x := Icc_mem_nhds (by linarith) (by linarith)
  exact (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := F) (F' := V) (bound := fun _ => C) hn
    (.of_forall fun z => (slice hc z).aestronglyMeasurable)
    ((slice hc x).intervalIntegrable _ _) (slice hv x).aestronglyMeasurable
    (.of_forall fun t ht z hz => hC (z,t) ⟨hz,uIoc_subset_uIcc ht⟩)
    intervalIntegrable_const (.of_forall fun t _ z _ => hd z t)).2

theorem boundary (hc : Continuous F.uncurry) (hs : Continuous s) (hd : HasDerivAt s s' x) :
    HasDerivAt (fun z => ∫ t in s x..s z, F z t) (s' * F x (s x)) x := by
  let G (z t : ℝ) := F z ((s z - s x) * t + s x)
  let A (z : ℝ) := ∫ t in (0:ℝ)..1, G z t
  have hg : Continuous G.uncurry :=
    hc.comp (continuous_fst.prodMk (((hs.comp continuous_fst).sub continuous_const).mul
      continuous_snd |>.add continuous_const))
  have ha : Continuous A :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hg 0 1
  have hx : A x = F x (s x) := by simp [A,G]
  have he (z : ℝ) : (s z - s x)*A z = ∫ t in s x..s z, F z t := by
    simpa [A, G, smul_eq_mul] using intervalIntegral.smul_integral_comp_mul_add
      (a := 0) (b := 1) (F z) (s z - s x) (s x)
  rw [← hx, hasDerivAt_iff_tendsto_slope]
  apply (hd.tendsto_slope.mul (ha.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)).congr'
  refine .of_forall fun z => ?_
  simp only [slope_def_field, ← he, sub_self, zero_mul, sub_zero]
  ring

theorem lower (hc : Continuous F.uncurry) (hv : Continuous V.uncurry)
    (hd : ∀ u v, HasDerivAt (fun z => F z v) (V u v) u) (hs : Continuous s)
    (hd' : HasDerivAt s s' x) (b : ℝ) :
    HasDerivAt (fun z => ∫ t in s z..b, F z t)
      ((∫ t in s x..b, V x t) - s' * F x (s x)) x := by
  apply ((fixed hc hv hd x (s x) b).fun_sub (boundary hc hs hd')).congr_of_eventuallyEq
  refine .of_forall fun z => ?_
  apply eq_sub_iff_add_eq.mpr
  rw [add_comm]
  exact intervalIntegral.integral_add_adjacent_intervals ((slice hc z).intervalIntegrable _ _)
      ((slice hc z).intervalIntegrable _ _)

end Mettapedia.Analysis.MovingIntegral
