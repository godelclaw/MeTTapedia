import MettapediaNS.CIVSobolevRepresentative
import MettapediaNS.CIVLocalComparison

/-!
# Comparison with a drift specified by its weak spatial derivative

The Lipschitz representative constructed from a bounded weak derivative
must describe the same equation. Spatial almost-everywhere replacement
preserves both weak divergence and the actual weak time equation. This
gives a direct comparison consumer for the constructed representatives.

This consumer supplies weak-derivative data at every time. The subsequent
`CIVEssentialComparison` repairs exceptional times and merely essential
bounds on the other fields while preserving the weak equation.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section

namespace Mettapedia.FluidDynamics.NavierStokes.CIVSobolevComparison

open Set Filter Function MeasureTheory ContinuousLinearMap
open CIVWeakTimeEquation CIVLocalComparison CIVSobolevRepresentative CIVTransportCommutator
open scoped Topology NNReal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {μ : Measure E} [μ.IsAddHaarMeasure]

omit [FiniteDimensional ℝ E] [BorelSpace E] [μ.IsAddHaarMeasure] in
/-- Replacing the drift and divergence on spatial null sets preserves
the weak divergence identity against the same compact C1 tests. -/
theorem hasWeakDivergence_congr {B B' : E → E} {d d' : E → ℝ}
    (h : HasWeakDivergence B d μ) (hB : B =ᵐ[μ] B') (hd : d =ᵐ[μ] d') :
    HasWeakDivergence B' d' μ := by
  intro φ hφ hc
  rw [← h φ hφ hc]
  apply integral_congr_ae
  filter_upwards [hB, hd] with x hx hdx
  rw [hx, hdx]

/-- Spatial replacement of the drift preserves the actual scalar PDE,
its locally integrable flux and its nonzero divergence correction. -/
theorem weak_solution_change_drift {n : ℕ} {V : Fin n → E} {I : Set ℝ}
    {B B' : ℝ → E → E} {d q : ℝ → E → ℝ}
    (hw : WeakSolutionOn I V B d q μ)
    (hBm : Measurable (uncurry B)) (hB'm : Measurable (uncurry B'))
    (he : ∀ t, B t =ᵐ[μ] B' t) : WeakSolutionOn I V B' d q μ := by
  have hp : uncurry B =ᵐ[volume.prod μ] uncurry B' :=
    (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun hBm hB'm)).mpr
      (Eventually.of_forall he)
  refine ⟨fun t ht => hasWeakDivergence_congr (hw.divergence t ht) (he t) EventuallyEq.rfl,
    hw.scalar_locallyIntegrable, ?_, hw.correction_locallyIntegrable, ?_⟩
  · apply hw.flux_locallyIntegrable.congr
    filter_upwards [ae_restrict_of_ae hp] with p hpeq
    exact congrArg (fun v => q p.1 p.2 • v) hpeq
  · intro φ hφ hc hs
    rw [← hw.equation φ hφ hc hs]
    apply integral_congr_ae
    exact Eventually.of_forall fun t => integral_congr_ae ((he t).mono fun y hy => by
      simp only [testOperator, hy])

/-- The sharp comparison bound follows from the actual weak equation
and a bounded weak drift derivative. No Lipschitz representative is
supplied as a premise. -/
theorem weak_solution_abs_comparison_of_weak_fderiv
    {n : ℕ} {V : Fin n → E} {a b δ : ℝ} (hab : a < b) (hδ : 0 < δ)
    {B : ℝ → E → E} {g : ℝ → E → E →L[ℝ] E} {d q : ℝ → E → ℝ}
    {L : ℝ≥0} {U P D : ℝ}
    (hw : WeakSolutionOn (Ioo (a - δ) (b + δ)) V B d q μ)
    (hBm : Measurable (uncurry B)) (hdm : Measurable (uncurry d))
    (hqm : Measurable (uncurry q))
    (hgrad : ∀ t, HasWeakFDeriv (B t) (g t) μ)
    (hBi : ∀ t, LocallyIntegrable (B t) μ) (hgi : ∀ t, LocallyIntegrable (g t) μ)
    (hgb : ∀ t, ∀ᵐ x ∂μ, ‖g t x‖ ≤ L)
    (hBb : ∀ t ∈ Ioo (a - δ) (b + δ), ∀ᵐ x ∂μ, ‖B t x‖ ≤ P)
    (hdb : ∀ t ∈ Ioo (a - δ) (b + δ), ∀ x, |d t x| ≤ D)
    (hqb : ∀ t ∈ Ioo (a - δ) (b + δ), ∀ x, |q t x| ≤ U)
    (hD : 0 ≤ D) (hU : 0 ≤ U) :
    ∀ᵐ s ∂volume.restrict (Icc a b), ∀ M : ℝ, 0 ≤ M →
      (∀ᵐ x ∂μ, |q s x| ≤ M) →
      ∀ᵐ t ∂volume.restrict (Icc s b), ∀ᵐ x ∂μ, |q t x| ≤ M := by
  obtain ⟨B', hB'm, hB', hbound⟩ := exists_measurable_lipschitz_representatives
    hBm.stronglyMeasurable hgrad hBi hgi hgb
  exact weak_solution_abs_comparison_local hab hδ
    (weak_solution_change_drift hw hBm hB'm.measurable (fun t => (hB' t).2))
    hB'm.measurable hdm hqm (fun t _ => (hB' t).1)
    (fun t ht => hbound t P (hBb t ht)) hdb hqb hD hU

end Mettapedia.FluidDynamics.NavierStokes.CIVSobolevComparison
