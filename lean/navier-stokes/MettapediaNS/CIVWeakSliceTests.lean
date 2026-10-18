import MettapediaNS.CIVWeakFieldLimit
import Mathlib.MeasureTheory.Measure.SeparableMeasure
import Mathlib.Topology.Metrizable.Basic
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff

/-!
# Common times for the spatial tests of a weak derivative

Space-time weak derivative identities initially give a different null set
of times for each spatial test. A countable dense subset of the actual
L2 test-pair range gives one good-time set. Continuity of the slice
pairings then recovers every test on that set.

The directional consumer is for the fields extracted by
`CIVDriftCompactness`: it retains the actual scalar fields and restricted
spatial integrals. Deriving its per-test time identities from the
space-time equation and assembling the full vector derivative remain
separate steps.
-/

set_option autoImplicit false
noncomputable section

namespace Mettapedia.FluidDynamics.NavierStokes.CIVWeakSliceTests

open Set Filter MeasureTheory
open scoped Topology ContDiff

/-- Continuous tests indexed by a separable metric space share one set
of good times. No measurability or continuity in time is assumed. -/
theorem ae_all_continuous_tests {T H : Type*} [MeasurableSpace T]
    [PseudoMetricSpace H] [SecondCountableTopology H] {ν : Measure T}
    {S : Set H} {F : T → H → ℝ}
    (hF : ∀ t, Continuous (F t))
    (h : ∀ z ∈ S, ∀ᵐ t ∂ν, F t z = 0) :
    ∀ᵐ t ∂ν, ∀ z ∈ S, F t z = 0 := by
  obtain ⟨D, hDS, hDc, hSD⟩ :=
    (TopologicalSpace.IsSeparable.of_separableSpace S).exists_countable_dense_subset
  have hgood : ∀ᵐ t ∂ν, ∀ z ∈ D, F t z = 0 :=
    (ae_ball_iff hDc).2 (fun z hz => h z (hDS hz))
  filter_upwards [hgood] with t ht
  have hc : IsClosed {z | F t z = 0} := isClosed_eq (hF t) continuous_const
  have hD : D ⊆ {z | F t z = 0} := fun z hz => ht z hz
  exact fun z hz => (closure_minimal hD hc) (hSD hz)

/-- The index set of spatial tests may be uncountable: the common-time
argument uses their image in the separable product of two L2 spaces. -/
theorem ae_all_L2_pairings {T X ι : Type*} [MeasurableSpace T]
    [MeasurableSpace X] {ν : Measure T} {μ : Measure X} [IsSeparable μ]
    (A B : T → Lp ℝ 2 μ) (φ ψ : ι → Lp ℝ 2 μ)
    (h : ∀ i, ∀ᵐ t ∂ν,
      inner ℝ (A t) (φ i) + inner ℝ (B t) (ψ i) = 0) :
    ∀ᵐ t ∂ν, ∀ i,
      inner ℝ (A t) (φ i) + inner ℝ (B t) (ψ i) = 0 := by
  let : Fact ((2 : ENNReal) ≠ ⊤) := ⟨by norm_num⟩
  have hall := ae_all_continuous_tests (ν := ν)
    (S := range (fun i => (φ i, ψ i)))
    (F := fun t z => inner ℝ (A t) z.1 + inner ℝ (B t) z.2)
    (fun t => by fun_prop)
    (by rintro z ⟨i, rfl⟩; exact h i)
  filter_upwards [hall] with t ht
  exact fun i => ht _ ⟨i, rfl⟩

private theorem inner_toLp_eq_integral {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {f g : X → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    inner ℝ (hf.toLp f) (hg.toLp g) = ∫ x, f x * g x ∂μ := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with x hfx hgx
  simp [hfx, hgx, mul_comm]

/-- One common good-time set for actual integral pairings. Invalid L2
slices are discarded only on the supplied null time set; neither field
is replaced on a valid slice. -/
theorem ae_all_integral_pairings {T X ι : Type*} [MeasurableSpace T]
    [MeasurableSpace X] {ν : Measure T} {μ : Measure X} [IsSeparable μ]
    (a b : T → X → ℝ) (φ ψ : ι → X → ℝ)
    (hab : ∀ᵐ t ∂ν, MemLp (a t) 2 μ ∧ MemLp (b t) 2 μ)
    (hφ : ∀ i, MemLp (φ i) 2 μ) (hψ : ∀ i, MemLp (ψ i) 2 μ)
    (h : ∀ i, ∀ᵐ t ∂ν,
      (∫ x, a t x * φ i x ∂μ) + (∫ x, b t x * ψ i x ∂μ) = 0) :
    ∀ᵐ t ∂ν, ∀ i,
      (∫ x, a t x * φ i x ∂μ) + (∫ x, b t x * ψ i x ∂μ) = 0 := by
  classical
  let A (t : T) : Lp ℝ 2 μ :=
    if ha : MemLp (a t) 2 μ then ha.toLp (a t) else 0
  let B (t : T) : Lp ℝ 2 μ :=
    if hb : MemLp (b t) 2 μ then hb.toLp (b t) else 0
  have hA (t : T) (ha : MemLp (a t) 2 μ) (i : ι) :
      inner ℝ (A t) ((hφ i).toLp (φ i)) = ∫ x, a t x * φ i x ∂μ := by
    simpa only [A, dite_eq_left ha] using inner_toLp_eq_integral ha (hφ i)
  have hB (t : T) (hb : MemLp (b t) 2 μ) (i : ι) :
      inner ℝ (B t) ((hψ i).toLp (ψ i)) = ∫ x, b t x * ψ i x ∂μ := by
    simpa only [B, dite_eq_left hb] using inner_toLp_eq_integral hb (hψ i)
  have hpair (i : ι) : ∀ᵐ t ∂ν,
      inner ℝ (A t) ((hφ i).toLp (φ i)) +
        inner ℝ (B t) ((hψ i).toLp (ψ i)) = 0 := by
    filter_upwards [hab, h i] with t ht hi
    simpa only [hA t ht.1 i, hB t ht.2 i] using hi
  have hall := ae_all_L2_pairings A B
    (fun i => (hφ i).toLp (φ i)) (fun i => (hψ i).toLp (ψ i)) hpair
  filter_upwards [hab, hall] with t ht hi
  intro i
  simpa only [hA t ht.1 i, hB t ht.2 i] using hi i

/-- The actual directional weak-derivative integrals share one set of
times for all smooth compact spatial tests in the prescribed region.
This is the test quantifier needed by the lifted drift limit. -/
theorem ae_all_directional_tests {T E : Type*} [MeasurableSpace T]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {ν : Measure T} {μ : Measure E}
    [μ.IsAddHaarMeasure] {K : Set E} [IsSeparable (μ.restrict K)]
    (a b : T → E → ℝ) (v : E)
    (hab : ∀ᵐ t ∂ν,
      MemLp (a t) 2 (μ.restrict K) ∧ MemLp (b t) 2 (μ.restrict K))
    (h : ∀ φ : E → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ K →
      ∀ᵐ t ∂ν,
        (∫ x in K, a t x * CIVPartialDiffusion.directional v φ x ∂μ) +
          (∫ x in K, b t x * φ x ∂μ) = 0) :
    ∀ᵐ t ∂ν, ∀ φ : E → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ K →
      (∫ x in K, a t x * CIVPartialDiffusion.directional v φ x ∂μ) +
        (∫ x in K, b t x * φ x ∂μ) = 0 := by
  let Test := {φ : E → ℝ //
    ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧ tsupport φ ⊆ K}
  have hφ (i : Test) : MemLp (CIVPartialDiffusion.directional v i.1) 2 (μ.restrict K) :=
    ((CIVPartialDiffusion.directional_smooth i.2.1 v).continuous.memLp_of_hasCompactSupport
      (i.2.2.1.fderiv_apply ℝ v)).restrict K
  have hψ (i : Test) : MemLp i.1 2 (μ.restrict K) :=
    (i.2.1.continuous.memLp_of_hasCompactSupport i.2.2.1).restrict K
  have hall := ae_all_integral_pairings a b
    (fun i : Test => CIVPartialDiffusion.directional v i.1)
    (fun i : Test => i.1) hab hφ hψ
    (fun i => h i.1 i.2.1 i.2.2.1 i.2.2.2)
  filter_upwards [hall] with t ht
  intro φ hsm hc hK
  exact ht ⟨φ, hsm, hc, hK⟩

/-- The spatial weak derivative tests can be supplied as actual tested
time identities. Local integrability identifies each observation almost
everywhere, and separability then gives one time set for every test.
No spatial weak derivative slice is assumed in this consumer. -/
theorem ae_all_directional_tests_of_time_pairings {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {μ : Measure E}
    [μ.IsAddHaarMeasure] {K : Set E} [IsSeparable (μ.restrict K)]
    {I : Set ℝ} (hI : IsOpen I) (a b : ℝ → E → ℝ) (v : E)
    (hab : ∀ᵐ t ∂volume.restrict I,
      MemLp (a t) 2 (μ.restrict K) ∧ MemLp (b t) 2 (μ.restrict K))
    (hobs : ∀ φ : E → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ K →
      LocallyIntegrableOn (fun t =>
        (∫ x in K, a t x * CIVPartialDiffusion.directional v φ x ∂μ) +
          (∫ x in K, b t x * φ x ∂μ)) I volume)
    (heq : ∀ φ : E → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ K →
      ∀ ζ : ℝ → ℝ, ContDiff ℝ ∞ ζ → HasCompactSupport ζ → tsupport ζ ⊆ I →
        (∫ t, ζ t * ((∫ x in K, a t x * CIVPartialDiffusion.directional v φ x ∂μ) +
          (∫ x in K, b t x * φ x ∂μ))) = 0) :
    ∀ᵐ t ∂volume.restrict I, ∀ φ : E → ℝ,
      ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ K →
        (∫ x in K, a t x * CIVPartialDiffusion.directional v φ x ∂μ) +
          (∫ x in K, b t x * φ x ∂μ) = 0 := by
  apply ae_all_directional_tests a b v hab
  intro φ hφ hc hK
  have hz := hI.ae_eq_zero_of_integral_contDiff_smul_eq_zero (hobs φ hφ hc hK)
    (fun ζ hζ hζc hζI => by simpa only [smul_eq_mul] using heq φ hφ hc hK ζ hζ hζc hζI)
  exact (ae_restrict_iff' hI.measurableSet).2 hz

end Mettapedia.FluidDynamics.NavierStokes.CIVWeakSliceTests
