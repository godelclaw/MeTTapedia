import MettapediaNS.CIVWeakDerivativeSelection
import MettapediaNS.CIVAncientComparison

/-!
# Partial-diffusion comparison on an open time interval

This is the Sobolev-data consumer of the comparison argument in
Constantin--Ignatova--Vicol, arXiv:2609.20803v2, Lemma 3.3. Spatial weak
derivatives are only required to exist on almost every time slice. Their
jointly measurable selection and the weak divergence are constructed.
Bounds may depend on each compact time interval. The distributional
equation retains the divergence correction in the transport term.

A countable collection of rational intervals makes the exceptional set
of initial times independent of the later time interval and the bound.
The scalar is assumed locally bounded; this does not furnish a reserve
for the stretching source in an arbitrary Navier--Stokes evolution.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section

namespace Mettapedia.FluidDynamics.NavierStokes.CIVComparisonOn

open Set Filter Function MeasureTheory
open CIVWeakTimeEquation CIVSobolevRepresentative CIVWeakDerivativeSelection
open CIVEssentialComparison CIVAncientComparison
open scoped Topology NNReal ContDiff

section TimeArgument

variable {E : Type*} [MeasurableSpace E] {μ : Measure E}

private theorem comparison_on_open_interval {I : Set ℝ} (hI : IsOpen I)
    (hconn : OrdConnected I) {q : ℝ → E → ℝ}
    (hcomp : ∀ a b : ℝ, a < b → Icc a b ⊆ I →
      ∀ᵐ s ∂volume.restrict (Icc a b), ∀ M : ℝ, 0 ≤ M →
        (∀ᵐ x ∂μ, |q s x| ≤ M) →
        ∀ᵐ t ∂volume.restrict (Icc s b), ∀ᵐ x ∂μ, |q t x| ≤ M) :
    ∀ᵐ s ∂volume.restrict I, ∀ M : ℝ, 0 ≤ M →
      (∀ᵐ x ∂μ, |q s x| ≤ M) →
      ∀ᵐ t ∂volume.restrict (I ∩ Ioi s), ∀ᵐ x ∂μ, |q t x| ≤ M := by
  have hh (p : ℚ × ℚ) : ∀ᵐ s : ℝ, (p.1 : ℝ) < p.2 →
      Icc (p.1 : ℝ) (p.2 : ℝ) ⊆ I → s ∈ Icc (p.1 : ℝ) (p.2 : ℝ) →
      ∀ M : ℝ, 0 ≤ M → (∀ᵐ x ∂μ, |q s x| ≤ M) →
      ∀ᵐ t ∂volume.restrict (Icc s (p.2 : ℝ)), ∀ᵐ x ∂μ, |q t x| ≤ M := by
    by_cases hp : (p.1 : ℝ) < p.2 ∧ Icc (p.1 : ℝ) (p.2 : ℝ) ⊆ I
    · filter_upwards [ae_imp_of_ae_restrict (hcomp p.1 p.2 hp.1 hp.2)] with s hs
      exact fun _ _ => hs
    · exact Eventually.of_forall fun _ hab hsub => (hp ⟨hab, hsub⟩).elim
  filter_upwards [ae_restrict_of_ae (ae_all_iff.2 hh),
    ae_restrict_mem hI.measurableSet] with s hs hsI
  intro M hM hsM
  have ht (p : ℚ × ℚ) : ∀ᵐ t : ℝ, (p.1 : ℝ) < p.2 →
      Icc (p.1 : ℝ) (p.2 : ℝ) ⊆ I → s ∈ Icc (p.1 : ℝ) (p.2 : ℝ) →
      t ∈ Icc s (p.2 : ℝ) → ∀ᵐ x ∂μ, |q t x| ≤ M := by
    by_cases hp : (p.1 : ℝ) < p.2 ∧ Icc (p.1 : ℝ) (p.2 : ℝ) ⊆ I ∧
        s ∈ Icc (p.1 : ℝ) (p.2 : ℝ)
    · filter_upwards [ae_imp_of_ae_restrict (hs p hp.1 hp.2.1 hp.2.2 M hM hsM)]
        with t htp
      exact fun _ _ _ => htp
    · exact Eventually.of_forall fun _ hab hsub hsp => (hp ⟨hab, hsub, hsp⟩).elim
  filter_upwards [ae_restrict_of_ae (ae_all_iff.2 ht),
    ae_restrict_mem (hI.measurableSet.inter measurableSet_Ioi)] with t htt htI
  obtain ⟨l, u, hsl, hlu⟩ := mem_nhds_iff_exists_Ioo_subset.mp (hI.mem_nhds hsI)
  obtain ⟨a, hla, has⟩ := exists_rat_btwn hsl.1
  have haI : (a : ℝ) ∈ I := hlu ⟨hla, has.trans hsl.2⟩
  obtain ⟨l', u', htl, hlu'⟩ := mem_nhds_iff_exists_Ioo_subset.mp (hI.mem_nhds htI.1)
  obtain ⟨b, htb, hbu⟩ := exists_rat_btwn htl.2
  have hbI : (b : ℝ) ∈ I := hlu' ⟨htl.1.trans htb, hbu⟩
  exact htt (a, b) (has.trans (htI.2.trans htb)) (hconn.out haI hbI)
    ⟨has.le, (htI.2.trans htb).le⟩ ⟨htI.2.le, htb.le⟩

end TimeArgument

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {μ : Measure E} [μ.IsAddHaarMeasure]

/-- The divergence determined by the jointly measurable spatial
derivative selected from the drift. -/
def selectedDivergence (B : ℝ → E → E) (μ : Measure E) : ℝ → E → ℝ :=
  fun t x => LinearMap.trace ℝ E (selectedDerivative B μ t x).toLinearMap

/-- Local essential Sobolev bounds and scalar boundedness. The weak
derivatives are existential on each good slice, with no joint choice
premise. Constants may vary with the compact time interval. -/
def HasLocalSobolevBounds (I : Set ℝ) (B : ℝ → E → E)
    (q : ℝ → E → ℝ) (μ : Measure E) : Prop :=
  ∀ a b : ℝ, a < b → Icc a b ⊆ I → ∃ L : ℝ≥0, ∃ P U : ℝ,
    0 ≤ P ∧ 0 ≤ U ∧ ∀ᵐ t ∂volume.restrict (Icc a b),
      ∃ g : E → E →L[ℝ] E, HasWeakFDeriv (B t) g μ ∧
        LocallyIntegrable (B t) μ ∧ LocallyIntegrable g μ ∧
        (∀ᵐ x ∂μ, ‖g x‖ ≤ L) ∧ (∀ᵐ x ∂μ, ‖B t x‖ ≤ P) ∧
        (∀ᵐ x ∂μ, |q t x| ≤ U)

/-- Compact comparison without a supplied jointly measurable gradient.
The divergence in the equation is the actual selected derivative trace. -/
theorem weak_solution_abs_comparison_of_slice_derivatives
    {n : ℕ} {V : Fin n → E} {a b δ : ℝ} (hab : a < b) (hδ : 0 < δ)
    {B : ℝ → E → E} {q : ℝ → E → ℝ} {L : ℝ≥0} {P U : ℝ}
    (hP : 0 ≤ P) (hU : 0 ≤ U)
    (hBm : Measurable (uncurry B)) (hqm : Measurable (uncurry q))
    (hgood : ∀ᵐ t ∂volume.restrict (Ioo (a - δ) (b + δ)),
      ∃ g : E → E →L[ℝ] E, HasWeakFDeriv (B t) g μ ∧
        LocallyIntegrable (B t) μ ∧ LocallyIntegrable g μ ∧
        (∀ᵐ x ∂μ, ‖g x‖ ≤ L) ∧ (∀ᵐ x ∂μ, ‖B t x‖ ≤ P) ∧
        (∀ᵐ x ∂μ, |q t x| ≤ U))
    (heq : ∀ φ : ℝ → E → ℝ, ContDiff ℝ ∞ (uncurry φ) →
      HasCompactSupport (uncurry φ) →
      tsupport (uncurry φ) ⊆ Ioo (a - δ) (b + δ) ×ˢ univ →
      (∫ t, ∫ x, q t x * testOperator V B (selectedDivergence B μ) φ t x ∂μ) = 0) :
    ∀ᵐ s ∂volume.restrict (Icc a b), ∀ M : ℝ, 0 ≤ M →
      (∀ᵐ x ∂μ, |q s x| ≤ M) →
      ∀ᵐ t ∂volume.restrict (Icc s b), ∀ᵐ x ∂μ, |q t x| ≤ M := by
  apply weak_solution_abs_comparison_of_sobolev_data (g := selectedDerivative B μ)
    (L := L) hab hδ hP hU hBm
    (stronglyMeasurable_selectedDerivative hBm.stronglyMeasurable).measurable hqm _ heq
  filter_upwards [hgood] with t ht
  obtain ⟨g, hw, hBi, hgi, hgb, hBb, hqb⟩ := ht
  have he := selectedDerivative_ae_eq t hw hBi hgi
  refine ⟨weak_fderiv_congr_derivative hw he.symm, hBi, hgi.congr he.symm, ?_, hBb, hqb⟩
  filter_upwards [he, hgb] with x hx hbx
  rwa [hx]

private theorem exists_interval_margin {I : Set ℝ} (hI : IsOpen I)
    (hconn : OrdConnected I) {a b : ℝ} (hab : a < b) (hsub : Icc a b ⊆ I) :
    ∃ δ : ℝ, 0 < δ ∧ Icc (a - δ) (b + δ) ⊆ I := by
  obtain ⟨l, u, ha, hlu⟩ :=
    mem_nhds_iff_exists_Ioo_subset.mp (hI.mem_nhds (hsub ⟨le_rfl, hab.le⟩))
  obtain ⟨l', u', hb, hlu'⟩ :=
    mem_nhds_iff_exists_Ioo_subset.mp (hI.mem_nhds (hsub ⟨hab.le, le_rfl⟩))
  let δ := min ((a - l) / 2) ((u' - b) / 2)
  have hδ : 0 < δ := lt_min (half_pos (sub_pos.mpr ha.1)) (half_pos (sub_pos.mpr hb.2))
  have hδa : δ ≤ (a - l) / 2 := min_le_left _ _
  have hδb : δ ≤ (u' - b) / 2 := min_le_right _ _
  refine ⟨δ, hδ, hconn.out (hlu ?_) (hlu' ?_)⟩
  · exact ⟨by linarith, by linarith [ha.2]⟩
  · exact ⟨by linarith [hb.1], by linarith⟩

/-- Every compact interval inherits comparison from the locally bounded
Sobolev data and the actual weak equation on the surrounding open interval. -/
theorem weak_solution_abs_comparison_compact
    {n : ℕ} {V : Fin n → E} {I : Set ℝ} (hI : IsOpen I) (hconn : OrdConnected I)
    {B : ℝ → E → E} {q : ℝ → E → ℝ}
    (hBm : Measurable (uncurry B)) (hqm : Measurable (uncurry q))
    (hlocal : HasLocalSobolevBounds I B q μ)
    (heq : ∀ φ : ℝ → E → ℝ, ContDiff ℝ ∞ (uncurry φ) →
      HasCompactSupport (uncurry φ) → tsupport (uncurry φ) ⊆ I ×ˢ univ →
      (∫ t, ∫ x, q t x * testOperator V B (selectedDivergence B μ) φ t x ∂μ) = 0)
    {a b : ℝ} (hab : a < b) (hsub : Icc a b ⊆ I) :
    ∀ᵐ s ∂volume.restrict (Icc a b), ∀ M : ℝ, 0 ≤ M →
      (∀ᵐ x ∂μ, |q s x| ≤ M) →
      ∀ᵐ t ∂volume.restrict (Icc s b), ∀ᵐ x ∂μ, |q t x| ≤ M := by
  obtain ⟨δ, hδ, hmargin⟩ := exists_interval_margin hI hconn hab hsub
  obtain ⟨L, P, U, hP, hU, hgood⟩ := hlocal (a - δ) (b + δ) (by linarith) hmargin
  apply weak_solution_abs_comparison_of_slice_derivatives (V := V) (L := L)
    hab hδ hP hU hBm hqm
    (ae_restrict_of_ae_restrict_of_subset Ioo_subset_Icc_self hgood)
  intro φ hφ hc hs
  exact heq φ hφ hc (hs.trans (prod_mono (Ioo_subset_Icc_self.trans hmargin) subset_rfl))

/-- Sharp comparison on an arbitrary open time interval under the
Sobolev and essential-bound hypotheses of CIV Lemma 3.3. The good initial
times work for every initial bound and almost every later time in the interval. -/
theorem weak_solution_abs_comparison_on
    {n : ℕ} {V : Fin n → E} {I : Set ℝ} (hI : IsOpen I) (hconn : OrdConnected I)
    {B : ℝ → E → E} {q : ℝ → E → ℝ}
    (hBm : Measurable (uncurry B)) (hqm : Measurable (uncurry q))
    (hlocal : HasLocalSobolevBounds I B q μ)
    (heq : ∀ φ : ℝ → E → ℝ, ContDiff ℝ ∞ (uncurry φ) →
      HasCompactSupport (uncurry φ) → tsupport (uncurry φ) ⊆ I ×ˢ univ →
      (∫ t, ∫ x, q t x * testOperator V B (selectedDivergence B μ) φ t x ∂μ) = 0) :
    ∀ᵐ s ∂volume.restrict I, ∀ M : ℝ, 0 ≤ M →
      (∀ᵐ x ∂μ, |q s x| ≤ M) →
      ∀ᵐ t ∂volume.restrict (I ∩ Ioi s), ∀ᵐ x ∂μ, |q t x| ≤ M := by
  apply comparison_on_open_interval hI hconn
  exact fun _ _ hab hsub =>
    weak_solution_abs_comparison_compact hI hconn hBm hqm hlocal heq hab hsub

/-- A decaying ancient solution vanishes under local essential Sobolev
bounds, without chosen Lipschitz representatives or a joint derivative
selection as premises. Comparison is derived from its weak PDE. -/
theorem weak_ancient_solution_eq_zero_of_sobolev_data
    {n : ℕ} {V : Fin n → E} {T : ℝ}
    {B : ℝ → E → E} {q : ℝ → E → ℝ}
    (hBm : Measurable (uncurry B)) (hqm : Measurable (uncurry q))
    (hlocal : HasLocalSobolevBounds (Iio T) B q μ)
    (heq : ∀ φ : ℝ → E → ℝ, ContDiff ℝ ∞ (uncurry φ) →
      HasCompactSupport (uncurry φ) → tsupport (uncurry φ) ⊆ Iio T ×ˢ univ →
      (∫ t, ∫ x, q t x * testOperator V B (selectedDivergence B μ) φ t x ∂μ) = 0)
    (hpast : ∀ ε : ℝ, 0 < ε →
      ∃ c : ℝ, ∀ᵐ s ∂volume.restrict (Iio c), ∀ᵐ x ∂μ, |q s x| ≤ ε) :
    ∀ᵐ t ∂volume.restrict (Iio T), ∀ᵐ x ∂μ, q t x = 0 := by
  apply ancient_zero_of_comparison ?_ hpast
  intro a b hab hbT
  exact weak_solution_abs_comparison_compact isOpen_Iio ordConnected_Iio
    hBm hqm hlocal heq hab (fun _ hx => hx.2.trans_lt hbT)

/-- The ancient polynomial-decay conclusion of CIV Lemma 3.3 with
unchosen Sobolev slices and locally essential bounds. Continuous
representatives and traces then vanish by `CIVAncientComparison`. -/
theorem weak_ancient_solution_eq_zero_of_sobolev_polynomial_decay
    {n : ℕ} {V : Fin n → E} {T C κ : ℝ}
    {B : ℝ → E → E} {q : ℝ → E → ℝ}
    (hBm : Measurable (uncurry B)) (hqm : Measurable (uncurry q))
    (hlocal : HasLocalSobolevBounds (Iio T) B q μ)
    (heq : ∀ φ : ℝ → E → ℝ, ContDiff ℝ ∞ (uncurry φ) →
      HasCompactSupport (uncurry φ) → tsupport (uncurry φ) ⊆ Iio T ×ˢ univ →
      (∫ t, ∫ x, q t x * testOperator V B (selectedDivergence B μ) φ t x ∂μ) = 0)
    (hκ : 0 < κ)
    (hdecay : ∀ᵐ s ∂volume.restrict (Iio (min (-1) T)), ∀ᵐ x ∂μ,
      |q s x| ≤ C * |s| ^ (-κ)) :
    ∀ᵐ t ∂volume.restrict (Iio T), ∀ᵐ x ∂μ, q t x = 0 := by
  exact weak_ancient_solution_eq_zero_of_sobolev_data hBm hqm hlocal heq
    (uniform_past_smallness_of_polynomial_decay hκ hdecay)

end Mettapedia.FluidDynamics.NavierStokes.CIVComparisonOn
