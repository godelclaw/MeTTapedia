import MettapediaNS.CIVSwirlSourcePairing

/-!
# Circulation removes the source of the actual anisotropically rescaled swirl

These are the swirl normalization and source-removal steps of CIV,
arXiv:2609.20803v2, Section 4 and Remark 5.2. The original profile is
sampled at radial scale `ε^(1/2)`, axial scale `ε^(1/2-h)` and time scale
`ε`. Its normalized swirl is multiplied by `ε^(1/2+h)`.

Original circulation bounded by `D` becomes rescaled circulation bounded
by `D ε^h`. A polynomial original velocity bound is allowed. This produces
local L1 vanishing and vanishing against actual axial test derivatives.
The circulation and polynomial velocity estimates remain hypotheses;
constructing them from an NS evolution is a separate PDE step.
-/

set_option autoImplicit false
noncomputable section

namespace Mettapedia.FluidDynamics.NavierStokes.CIVSwirlRescaling

open Set Filter MeasureTheory Metric Function
open CIVLiftedSwirlSource CIVSwirlSourcePairing
open scoped Topology ContDiff

/-- Original swirl observed in the anisotropic coordinates. The pair
`a` consists of rescaled time and axial position. -/
def sampledSwirl (u : ℝ → ℝ → ℝ → ℝ) (ε h c : ℝ) (a : ℝ × ℝ) (R : ℝ) : ℝ :=
  u (ε ^ (1 / 2 : ℝ) * R) (c + ε ^ (1 / 2 - h) * a.2) (ε * a.1)

/-- CIV's normalized swirl `S = λ δ uθ`. -/
def rescaledSwirl (u : ℝ → ℝ → ℝ → ℝ) (ε h c : ℝ) (a : ℝ × ℝ) (R : ℝ) : ℝ :=
  ε ^ (1 / 2 + h) * sampledSwirl u ε h c a R

/-- Exact circulation identity: radial scaling and swirl normalization
leave one factor `ε^h` multiplying the original circulation. -/
theorem rescaled_circulation_eq (u : ℝ → ℝ → ℝ → ℝ) {ε : ℝ} (hε : 0 < ε)
    (h c : ℝ) (a : ℝ × ℝ) (R : ℝ) :
    R * rescaledSwirl u ε h c a R =
      ε ^ h * ((ε ^ (1 / 2 : ℝ) * R) * sampledSwirl u ε h c a R) := by
  dsimp [rescaledSwirl]
  rw [Real.rpow_add hε]
  ring

/-- The original circulation bound supplies the rescaled circulation bound. -/
theorem rescaled_circulation_bound {u : ℝ → ℝ → ℝ → ℝ} {ε h c D R : ℝ}
    (hε : 0 < ε) {a : ℝ × ℝ}
    (hu : |(ε ^ (1 / 2 : ℝ) * R) * sampledSwirl u ε h c a R| ≤ D) :
    |R * rescaledSwirl u ε h c a R| ≤ D * ε ^ h := by
  rw [rescaled_circulation_eq u hε, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hε h), mul_comm D]
  exact mul_le_mul_of_nonneg_left hu (Real.rpow_nonneg hε.le h)

/-- Any polynomial original velocity bound produces a polynomial bound
on the normalized swirl, with its exponent retained exactly. -/
theorem rescaled_velocity_bound {u : ℝ → ℝ → ℝ → ℝ} {ε h c K N R : ℝ}
    (hε : 0 < ε) {a : ℝ × ℝ}
    (hu : |sampledSwirl u ε h c a R| ≤ K * ε ^ (-N)) :
    |rescaledSwirl u ε h c a R| ≤ K * ε ^ (1 / 2 + h - N) := by
  rw [rescaledSwirl, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hε (1 / 2 + h))]
  calc
    _ ≤ ε ^ (1 / 2 + h) * (K * ε ^ (-N)) :=
      mul_le_mul_of_nonneg_left hu (Real.rpow_nonneg hε.le _)
    _ = K * (ε ^ (1 / 2 + h) * ε ^ (-N)) := by ring
    _ = _ := by rw [← Real.rpow_add hε, sub_eq_add_neg]

/-- The rescaled profile is measurable because the original field is;
there is no independent measurability assumption on rescaled sources. -/
theorem measurable_rescaledSwirl {u : ℝ → ℝ → ℝ → ℝ}
    (hu : Measurable (fun p : (ℝ × ℝ) × ℝ => u p.2 p.1.2 p.1.1)) (ε h c : ℝ) :
    Measurable (uncurry (rescaledSwirl u ε h c)) := by
  have hp : Measurable (fun p : (ℝ × ℝ) × ℝ =>
      ((ε * p.1.1, c + ε ^ (1 / 2 - h) * p.1.2), ε ^ (1 / 2 : ℝ) * p.2)) :=
    ((measurable_const.mul measurable_fst.fst).prodMk
      (measurable_const.add (measurable_const.mul measurable_fst.snd))).prodMk
        (measurable_const.mul measurable_snd)
  change Measurable (fun p : (ℝ × ℝ) × ℝ =>
    ε ^ (1 / 2 + h) * u (ε ^ (1 / 2 : ℝ) * p.2)
      (c + ε ^ (1 / 2 - h) * p.1.2) (ε * p.1.1))
  exact measurable_const.mul (hu.comp hp)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [Nontrivial E] [MeasurableSpace E] [BorelSpace E]
  {μ : Measure E} [μ.IsAddHaarMeasure]
  {ρ : Measure (ℝ × ℝ)} [IsFiniteMeasure ρ]

/-- Source removal for the actual rescaling of a fixed original swirl
field. Original circulation and velocity bounds are needed only eventually
on the sampled cylinder. The conclusion includes integrable weak pairings
against every compact smooth test. -/
theorem rescaled_source_control (hdim : Module.finrank ℝ E = 4)
    {u : ℝ → ℝ → ℝ → ℝ} {ε c : ℕ → ℝ} {K D L h N : ℝ}
    (hu : Measurable (fun y : (ℝ × ℝ) × ℝ => u y.2 y.1.2 y.1.1))
    (hε : Tendsto ε atTop (𝓝[>] 0))
    (hK : 0 < K) (hD : 0 < D) (hL : 0 < L) (hh : 0 < h)
    (hb : ∀ᶠ n in atTop, ∀ᵐ a ∂ρ,
      Continuous (fun r => u r (c n + (ε n) ^ (1 / 2 - h) * a.2) ((ε n) * a.1)) ∧
      (∀ r ∈ Icc 0 L, |sampledSwirl u (ε n) h (c n) a r| ≤ K * (ε n) ^ (-N)) ∧
      (∀ r ∈ Icc 0 L, |((ε n) ^ (1 / 2 : ℝ) * r) *
        sampledSwirl u (ε n) h (c n) a r| ≤ D)) :
    Tendsto (fun n => ∫ y : (ℝ × ℝ) × E,
      ‖liftedSource (rescaledSwirl u (ε n) h (c n) y.1) y.2‖
        ∂ρ.prod (μ.restrict (ball 0 L))) atTop (𝓝 0) ∧
    ∀ φ : (ℝ × ℝ) × E → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      (∀ᶠ n in atTop, Integrable (fun y =>
        liftedSource (rescaledSwirl u (ε n) h (c n) y.1) y.2 *
          fderiv ℝ φ y ((0, 1), (0 : E))) (ρ.prod (μ.restrict (ball 0 L)))) ∧
      Tendsto (fun n => -(∫ y,
        liftedSource (rescaledSwirl u (ε n) h (c n) y.1) y.2 *
          fderiv ℝ φ y ((0, 1), (0 : E)) ∂ρ.prod (μ.restrict (ball 0 L))))
        atTop (𝓝 0) := by
  have hm (n : ℕ) := measurable_rescaledSwirl hu (ε n) h (c n)
  have hprofiles : ∀ᶠ n in atTop, ∀ᵐ a ∂ρ,
      Continuous (rescaledSwirl u (ε n) h (c n) a) ∧
      (∀ r ∈ Icc 0 L, |rescaledSwirl u (ε n) h (c n) a r| ≤
        K * (ε n) ^ (1 / 2 + h - N)) ∧
      (∀ r ∈ Icc 0 L, |r * rescaledSwirl u (ε n) h (c n) a r| ≤ D * (ε n) ^ h) := by
    filter_upwards [hb, hε.eventually self_mem_nhdsWithin] with n hn hnpos
    filter_upwards [hn] with a ha
    refine ⟨?_, fun r hr => rescaled_velocity_bound hnpos (ha.2.1 r hr),
      fun r hr => rescaled_circulation_bound hnpos (ha.2.2 r hr)⟩
    exact continuous_const.mul (ha.1.comp (continuous_const.mul continuous_id))
  refine ⟨cylinder_source_tendsto_zero hdim hm hε hK hD hL hh hprofiles, ?_⟩
  intro φ hφ hc
  exact axial_test_source_pairing_tendsto_zero hdim hm hε hK hD hL hh hprofiles hφ hc

end Mettapedia.FluidDynamics.NavierStokes.CIVSwirlRescaling
