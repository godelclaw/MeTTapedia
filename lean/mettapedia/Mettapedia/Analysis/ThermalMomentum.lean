import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# An interval detected by a thermal rotation identity

After taking the volume limit, the change in angle and the two
opposite shifts give a relation between two signed measures. We
keep each signed measure as a difference of positive measures.
The sine quotient on the shift side gives a mixture of intervals.
-/

set_option autoImplicit false
noncomputable section
open Real Set MeasureTheory Filter

namespace Mettapedia.Analysis.ThermalMomentum

variable (R : ℝ) (γ : Measure ℝ)

/-- The density at v records all positive radii that exceed |v|. -/
def mixture := (volume.restrict (Ioo (-R) R)).withDensity (fun v => γ (Ioi |v|))

theorem measurable_tail : Measurable (fun v : ℝ => γ (Ioi |v|)) := by
  have ha : Antitone (fun x : ℝ => γ (Ioi x)) :=
    fun _ _ h => measure_mono (Ioi_subset_Ioi h)
  exact ha.measurable.comp (show Measurable (fun x : ℝ => |x|) by fun_prop)

instance [IsFiniteMeasure γ] : IsFiniteMeasure (mixture R γ) where
  measure_univ_lt_top := by
    unfold mixture
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    refine lt_of_le_of_lt (lintegral_mono (g := fun _ => γ univ)
      (fun _ => measure_mono (subset_univ _))) ?_
    rw [lintegral_const, Measure.restrict_apply_univ, volume_Ioo]
    finiteness

private def wave (t x : ℝ) := Complex.exp ((t:ℂ) * x * Complex.I)

private theorem norm_wave (t x : ℝ) : ‖wave t x‖ = 1 := by
  simp [wave, Complex.norm_exp]

private theorem box {r : ℝ} (hr : 0 ≤ r) (t : ℝ) :
    (∫ x in Ioo (-r) r, wave t x) = 2 * (r:ℂ) * sinc (r*t) := by
  rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le (by linarith)]
  by_cases ht : t = 0
  · simp [ht, wave, Complex.real_smul]
    ring
  have h := intervalIntegral.smul_integral_comp_mul_right (a := -r) (b := r)
    (fun x : ℝ => Complex.exp (x * Complex.I)) t
  rw [neg_mul, integral_exp_mul_I_eq_sinc] at h
  simp only [Complex.real_smul, Complex.ofReal_mul] at h
  apply mul_left_cancel₀ (show (t:ℂ) ≠ 0 by exact_mod_cast ht)
  unfold wave
  rw [show (fun x : ℝ => Complex.exp ((t:ℂ) * x * Complex.I)) =
      (fun x : ℝ => Complex.exp ((x:ℂ) * t * Complex.I)) by
          funext x; rw [mul_comm (t:ℂ)], h]
  ring

/-- Truncating the radii above R is equivalent to restricting the mixture
to the open interval of radius R. -/
theorem transform [IsFiniteMeasure γ] (hR : 0 < R) (t : ℝ) :
    charFun (mixture R γ) t =
      ∫ p, 2 * (min R (max 0 p) : ℝ) * (sinc (min R (max 0 p) * t) : ℂ) ∂γ := by
  let F (x p : ℝ) := (Ioi |x|).indicator (fun _ => wave t x) p
  let μ : Measure ℝ := volume.restrict (Ioo (-R) R)
  have hi : Integrable (Function.uncurry F) (μ.prod γ) := by
    have hu : Function.uncurry F =
        {z : ℝ × ℝ | |z.1| < z.2}.indicator (fun z => wave t z.1) := by
      funext a
      simp [Function.uncurry,F,Set.indicator]
    rw [hu]
    refine Integrable.indicator ?_ (measurableSet_lt (by fun_prop) (by fun_prop))
    exact Integrable.mono' (integrable_const 1)
      (by unfold wave; fun_prop) (ae_of_all _ fun z => (norm_wave t z.1).le)
  rw [charFun_apply_real, mixture, integral_withDensity_eq_integral_toReal_smul
    (measurable_tail γ) (ae_of_all _ fun x => measure_lt_top γ _)]
  have he (x : ℝ) : (γ (Ioi |x|)).toReal • wave t x = ∫ p, F x p ∂γ := by
    exact (integral_indicator_const _ measurableSet_Ioi).symm
  change (∫ x, (γ (Ioi |x|)).toReal • wave t x ∂μ) = _
  simp_rw [he]
  rw [integral_integral_swap hi]
  refine integral_congr_ae (ae_of_all _ fun p => ?_)
  have hf : (fun x => F x p) = (Ioo (-max 0 p) (max 0 p)).indicator (wave t) := by
    funext x
    have hp : |x| < p ↔ -max 0 p < x ∧ x < max 0 p := by
      rw [← abs_lt, lt_max_iff, or_iff_right (not_lt.mpr (abs_nonneg x))]
    simp only [F, indicator, mem_Ioi, mem_Ioo, hp]
  dsimp only [μ]
  rw [hf, integral_indicator measurableSet_Ioo, Measure.restrict_restrict measurableSet_Ioo,
      Ioo_inter_Ioo, max_comm, min_comm, show max (-R) (-max 0 p) = -min R (max 0 p) by grind]
  exact box (le_min hR.le (le_max_left _ _)) t

private theorem char_add (α β : Measure ℝ) [IsFiniteMeasure α] [IsFiniteMeasure β] (t : ℝ) :
    charFun (α + β) t = charFun α t + charFun β t := by
  have hw (μ : Measure ℝ) [IsFiniteMeasure μ] : Integrable (wave t) μ :=
    Integrable.mono' (integrable_const 1) (by unfold wave; fun_prop)
      (ae_of_all _ fun z => (norm_wave t z).le)
  simp only [charFun_apply_real]
  exact integral_add_measure (hw α) (hw β)

variable {R γ} {α β δ : Measure ℝ} [IsFiniteMeasure α] [IsFiniteMeasure β]
  [IsFiniteMeasure γ] [IsFiniteMeasure δ]

/-- At frequency zero this uses the continuous value of the sine quotient. -/
theorem identify (hR : 0 < R)
    (h : ∀ t : ℝ, charFun α t - charFun β t =
      (∫ p, 2 * (min R (max 0 p) : ℝ) * (sinc (min R (max 0 p) * t) : ℂ) ∂γ) -
      (∫ p, 2 * (min R (max 0 p) : ℝ) * (sinc (min R (max 0 p) * t) : ℂ) ∂δ)) :
    α + mixture R δ = β + mixture R γ := by
  apply Measure.ext_of_charFun
  funext t
  rw [char_add, char_add, transform R γ hR, transform R δ hR]
  exact (sub_eq_sub_iff_add_eq_add.mp (h t)).trans (add_comm _ _)

omit [IsFiniteMeasure γ] in
private theorem shrink {x : ℝ} {a : ENNReal}
    (hx : x < R) (hd : a < γ (Ioi x)) : ∃ y ∈ Ioo x R, a < γ (Ioi y) := by
  let f : Ioo x R → Set ℝ := fun y => Ioi y.val
  have hm : Antitone f := fun _ _ h => Ioi_subset_Ioi h
  have he : (⋃ y, f y) = Ioi x := by
    refine le_antisymm (iUnion_subset fun y => Ioi_subset_Ioi y.property.1.le) ?_
    intro z hz
    obtain ⟨y,hy,hy'⟩ := exists_between (lt_min hx (show x < z from hz))
    exact mem_iUnion.mpr ⟨⟨y,hy,(lt_min_iff.mp hy').1⟩,(lt_min_iff.mp hy').2⟩
  rw [← he, hm.measure_iUnion, lt_iSup_iff] at hd
  obtain ⟨y,hy⟩ := hd
  exact ⟨y.val,y.property,hy⟩

omit [IsFiniteMeasure α] [IsFiniteMeasure β] [IsFiniteMeasure γ] in
/-- A positive excess in total mass gives a uniform Lebesgue lower
bound on two nondegenerate intervals away from zero. -/
theorem interval (hm : β univ < α univ) (hi : α + mixture R δ = β + mixture R γ) :
    ∃ a b : ℝ, 0 < a ∧ a < b ∧ b < R ∧
      ∃ c : ENNReal, 0 < c ∧
      ∀ S : Set ℝ, MeasurableSet S → (∀ x ∈ S, |x| ∈ Ioo a b) → c * volume S ≤ α S := by
  have he (S : Set ℝ) : α S + mixture R δ S = β S + mixture R γ S :=
    congrArg (fun μ : Measure ℝ => μ S) hi
  have ht : mixture R δ univ < mixture R γ univ := by
    by_contra! h
    exact hm.not_ge ((ENNReal.add_le_add_iff_right (measure_ne_top (mixture R δ) univ)).mp
      ((he univ).le.trans (add_le_add le_rfl h)))
  obtain ⟨x,hx,hx'⟩ : ∃ x ∈ Ioo (-R) R, δ (Ioi |x|) < γ (Ioi |x|) := by
    by_contra! hh
    apply ht.not_ge
    apply withDensity_mono
    exact (ae_restrict_mem measurableSet_Ioo).mono fun x h => hh x h
  have hxr := abs_lt.mpr hx
  obtain ⟨b,hb,hb'⟩ := shrink hxr hx'
  obtain ⟨a,ha,ha'⟩ := exists_between hb.1
  let c := γ (Ioi b) - δ (Ioi |x|)
  refine ⟨a,b,lt_of_le_of_lt (abs_nonneg x) ha,ha',hb.2,c,tsub_pos_of_lt hb',?_⟩
  intro S hs hk
  apply (ENNReal.add_le_add_iff_right (measure_ne_top (mixture R δ) S)).mp
  rw [he]
  refine le_trans ?_ (le_add_self : mixture R γ S ≤ β S + mixture R γ S)
  have heq : S ∩ Ioo (-R) R = S := inter_eq_left.mpr
    (fun z hz => abs_lt.mp ((hk z hz).2.trans hb.2))
  unfold mixture
  rw [withDensity_apply _ hs, withDensity_apply _ hs, Measure.restrict_restrict hs, heq,
    ← Measure.restrict_apply_univ (μ := volume) (s := S), ← lintegral_const,
    ← lintegral_add_left measurable_const]
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem hs] with z hz
  have hd := measure_mono (μ := δ) (Ioi_subset_Ioi (ha.trans (hk z hz).1).le)
  have hg := measure_mono (μ := γ) (Ioi_subset_Ioi (hk z hz).2.le)
  exact (add_le_add le_rfl hd).trans
    ((tsub_add_cancel_of_le hb'.le).le.trans hg)

end Mettapedia.Analysis.ThermalMomentum
