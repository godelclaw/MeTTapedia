import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-!
# An input-dependent finite random image on compact spaces

A branch can have zero probability or collapse the input onto a lower
dimensional set. Integration against the mixture of image measures does
not require a density for the resulting law.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Finset
open scoped ENNReal

namespace Mettapedia.ProbabilityTheory.RandomImage

variable {X Y ι : Type*} [Fintype ι]
    [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X] [CompactSpace X]
    [TopologicalSpace Y] [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y]
    (μ : Measure X) (p : ι → C(X,ℝ)) (T : ι → C(X,Y))

def law : Measure Y :=
  ∑ i, (μ.withDensity fun x => ENNReal.ofReal (p i x)).map (T i)

variable [IsFiniteMeasure μ]

theorem test (hp : ∀ i x, 0 ≤ p i x) (F : C(Y,ℝ)) :
    ∫ y, F y ∂law μ p T = ∫ x, ∑ i, p i x * F (T i x) ∂μ := by
  have hfin (i : ι) : IsFiniteMeasure (μ.withDensity fun x => ENNReal.ofReal (p i x)) :=
    isFiniteMeasure_withDensity_ofReal
      ((p i).continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)).2
  rw [law,integral_finsetSum_measure,integral_finsetSum]
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_map_of_stronglyMeasurable (T i).continuous.measurable
      F.continuous.stronglyMeasurable,integral_withDensity_eq_integral_toReal_smul]
    · simp only [ENNReal.toReal_ofReal (hp i _),smul_eq_mul]
    · exact (p i).continuous.measurable.ennreal_ofReal
    · exact ae_of_all _ fun _ => ENNReal.ofReal_lt_top
  · intro i _
    exact ((p i).continuous.mul (F.continuous.comp (T i).continuous)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  · intro i _
    let _ := hfin i
    exact F.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

omit [IsFiniteMeasure μ] in
theorem probability [IsProbabilityMeasure μ] (hp : ∀ i x, 0 ≤ p i x)
    (ht : ∀ x, ∑ i, p i x = 1) : IsProbabilityMeasure (law μ p T) := by
  have he := test μ p T hp 1
  simp only [ContinuousMap.one_apply,mul_one,ht,integral_const,smul_eq_mul,
    Measure.real,measure_univ,ENNReal.toReal_one] at he
  exact ⟨(ENNReal.toReal_eq_one_iff _).mp he⟩

end Mettapedia.ProbabilityTheory.RandomImage
