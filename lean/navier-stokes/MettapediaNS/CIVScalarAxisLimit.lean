import MettapediaNS.CIVRescaledCompactness
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Strong scalar convergence across the null axis

The common off-axis limit is extended by zero on the axis. A uniform
scalar bound up to the axis then gives local convergence of every positive
integer power of the absolute error. In particular it supplies the L1 and
mean-square convergence needed for weak drift pairings. No continuity of
the zero extension at the axis is asserted.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section

namespace Mettapedia.FluidDynamics.NavierStokes.CIVScalarAxisLimit

open Set Function Filter MeasureTheory
open CIVPotentialLift CIVScalarCompactness
open _root_.NavierStokes.AxisymmetricFields (Profile)
open scoped Topology ContDiff NNReal

/-- Zero outside the off-axis ancient domain, including on the axis. -/
def zeroExtension {T : ℝ} (q : C(AncientDomain T, ℝ)) (p : ℝ × LiftSpace) : ℝ := by
  classical
  exact if h : p.1 ≤ T ∧ p.2.1 ≠ 0 then q ⟨p, h⟩ else 0

/-- The zero extension is globally measurable, even though continuity at
the axis is neither assumed nor concluded. -/
theorem measurable_zeroExtension {T : ℝ} (q : C(AncientDomain T, ℝ)) :
    Measurable (zeroExtension q) := by
  classical
  have hs : MeasurableSet {p : ℝ × LiftSpace | p.1 ≤ T ∧ p.2.1 ≠ 0} :=
    (isClosed_le continuous_fst continuous_const).measurableSet.inter
      (isOpen_ne_fun continuous_snd.fst continuous_const).measurableSet
  change Measurable (fun p : ℝ × LiftSpace =>
    if h : p.1 ≤ T ∧ p.2.1 ≠ 0 then q ⟨p, h⟩ else 0)
  convert q.continuous.measurable.dite (measurable_const (a := (0 : ℝ))) hs using 1
  funext p
  split_ifs with h₁ h₂ h₂
  · rfl
  · exact False.elim (h₂ h₁)
  · exact False.elim (h₁ h₂)
  · rfl

/-- The lifted spatial axis has zero space-time measure. -/
theorem ae_off_axis : ∀ᵐ p : ℝ × LiftSpace, p.2.1 ≠ 0 := by
  apply (Measure.ae_prod_iff_ae_ae
    (isOpen_ne_fun continuous_snd.fst continuous_const).measurableSet).2
  apply Eventually.of_forall
  intro t
  apply (Measure.ae_prod_iff_ae_ae
    (isOpen_ne_fun continuous_fst continuous_const).measurableSet).2
  filter_upwards [(volume : Measure (EuclideanSpace ℝ (Fin 4))).ae_ne 0] with X hX
  exact Eventually.of_forall fun _ => hX

/-- The extracted scalar converges almost everywhere on each compact
set of the ancient domain, including sets meeting the axis. -/
theorem ae_tendsto_zeroExtension {T : ℝ} {Q : ℕ → Profile}
    {q : C(AncientDomain T, ℝ)} {σ : ℕ → ℕ}
    (hlim : ∀ K, IsCompact K →
      TendstoUniformlyOn (fun n p => lift (Q (σ n)) p.1.1 p.1.2) q atTop K)
    {K : Set (ℝ × LiftSpace)} (hK : IsCompact K) (hKT : ∀ p ∈ K, p.1 ≤ T) :
    ∀ᵐ p ∂volume.restrict K,
      Tendsto (fun n => lift (Q (σ n)) p.1 p.2) atTop (𝓝 (zeroExtension q p)) := by
  filter_upwards [ae_restrict_of_ae ae_off_axis, ae_restrict_mem hK.measurableSet] with p hp hk
  let a : AncientDomain T := ⟨p, hKT p hk, hp⟩
  have ha := (hlim {a} isCompact_singleton).tendsto_at (mem_singleton a)
  simpa [zeroExtension, hKT p hk, hp, a] using ha

/-- The zero extension is a legitimate integrable multiplier on each
compact set when the original scalars have a uniform bound there. -/
theorem integrable_zeroExtension {T : ℝ} {Q : ℕ → Profile}
    (hQ : ∀ n, ContDiff ℝ ∞ (Q n)) {q : C(AncientDomain T, ℝ)} {σ : ℕ → ℕ}
    (hlim : ∀ K, IsCompact K →
      TendstoUniformlyOn (fun n p => lift (Q (σ n)) p.1.1 p.1.2) q atTop K)
    {K : Set (ℝ × LiftSpace)} (hK : IsCompact K) (hKT : ∀ p ∈ K, p.1 ≤ T)
    (M : ℝ≥0) (hb : ∀ n p, p ∈ K → |lift (Q n) p.1 p.2| ≤ M) :
    IntegrableOn (zeroExtension q) K := by
  let : IsFiniteMeasure (volume.restrict K) := isFiniteMeasure_restrict.mpr hK.measure_lt_top.ne
  have hp := ae_tendsto_zeroExtension hlim hK hKT
  have hm : AEStronglyMeasurable (zeroExtension q) (volume.restrict K) :=
    aestronglyMeasurable_of_tendsto_ae atTop
      (fun n => (lift_smooth (hQ (σ n))).continuous.aestronglyMeasurable) hp
  apply (integrable_const (M : ℝ)).mono' hm
  filter_upwards [hp, ae_restrict_mem hK.measurableSet] with p hp hk
  simpa only [Real.norm_eq_abs] using
    (le_of_tendsto hp.abs (Eventually.of_forall fun n => hb (σ n) p hk))

/-- The same scalar limit is in L2 on compact sets meeting the axis. This
allows it to test weak L2 drift limits, without assuming weak-star convergence. -/
theorem memLp_zeroExtension {T : ℝ} {Q : ℕ → Profile}
    (hQ : ∀ n, ContDiff ℝ ∞ (Q n)) {q : C(AncientDomain T, ℝ)} {σ : ℕ → ℕ}
    (hlim : ∀ K, IsCompact K →
      TendstoUniformlyOn (fun n p => lift (Q (σ n)) p.1.1 p.1.2) q atTop K)
    {K : Set (ℝ × LiftSpace)} (hK : IsCompact K) (hKT : ∀ p ∈ K, p.1 ≤ T)
    (M : ℝ≥0) (hb : ∀ n p, p ∈ K → |lift (Q n) p.1 p.2| ≤ M) :
    MemLp (zeroExtension q) 2 (volume.restrict K) := by
  let : IsFiniteMeasure (volume.restrict K) := isFiniteMeasure_restrict.mpr hK.measure_lt_top.ne
  apply MemLp.of_bound (integrable_zeroExtension hQ hlim hK hKT M hb).1 (M : ℝ)
  filter_upwards [ae_tendsto_zeroExtension hlim hK hKT,
    ae_restrict_mem hK.measurableSet] with p hp hk
  simpa only [Real.norm_eq_abs] using
    (le_of_tendsto hp.abs (Eventually.of_forall fun n => hb (σ n) p hk))

/-- Uniform scalar bounds up to the axis turn the extracted compact-uniform
off-axis convergence into strong local convergence, including the terminal
time. Each positive integer power of the error has integral tending to zero. -/
theorem tendsto_integral_pow_error {T : ℝ} {Q : ℕ → Profile}
    (hQ : ∀ n, ContDiff ℝ ∞ (Q n)) {q : C(AncientDomain T, ℝ)} {σ : ℕ → ℕ}
    (hlim : ∀ K, IsCompact K →
      TendstoUniformlyOn (fun n p => lift (Q (σ n)) p.1.1 p.1.2) q atTop K)
    {K : Set (ℝ × LiftSpace)} (hK : IsCompact K)
    (hKT : ∀ p ∈ K, p.1 ≤ T) (M : ℝ≥0)
    (hb : ∀ n p, p ∈ K → |lift (Q n) p.1 p.2| ≤ M)
    (m : ℕ) (hm : m ≠ 0) :
    Tendsto (fun n => ∫ p in K,
      |lift (Q (σ n)) p.1 p.2 - zeroExtension q p| ^ m) atTop (𝓝 0) := by
  let ν := (volume : Measure (ℝ × LiftSpace)).restrict K
  let : IsFiniteMeasure ν := isFiniteMeasure_restrict.mpr hK.measure_lt_top.ne
  have hmeas (n : ℕ) : AEStronglyMeasurable (uncurry (lift (Q (σ n)))) ν :=
    (lift_smooth (hQ (σ n))).continuous.aestronglyMeasurable
  have hpoint : ∀ᵐ p ∂ν,
      Tendsto (fun n => lift (Q (σ n)) p.1 p.2) atTop (𝓝 (zeroExtension q p)) :=
    ae_tendsto_zeroExtension hlim hK hKT
  have hqm : AEStronglyMeasurable (zeroExtension q) ν :=
    aestronglyMeasurable_of_tendsto_ae atTop hmeas hpoint
  have hqb : ∀ᵐ p ∂ν, |zeroExtension q p| ≤ M := by
    filter_upwards [hpoint, ae_restrict_mem hK.measurableSet] with p hp hk
    exact le_of_tendsto hp.abs (Eventually.of_forall fun n => hb (σ n) p hk)
  have hconv := tendsto_integral_of_dominated_convergence
    (μ := ν) (F := fun n p => |lift (Q (σ n)) p.1 p.2 - zeroExtension q p| ^ m)
    (f := fun _ => (0 : ℝ)) (fun _ => (2 * (M : ℝ)) ^ m)
    (fun n => by
      convert ((hmeas n).sub hqm).norm.pow m using 1 <;> rfl)
    (integrable_const _) (by
      intro n
      filter_upwards [hqb, ae_restrict_mem hK.measurableSet] with p hp hk
      have he : |lift (Q (σ n)) p.1 p.2 - zeroExtension q p| ≤ 2 * M := by
        have h := abs_sub (lift (Q (σ n)) p.1 p.2) (zeroExtension q p)
        linarith [hb (σ n) p hk]
      simp only [Real.norm_eq_abs, abs_pow, abs_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) he _) (by
      filter_upwards [hpoint] with p hp
      have hz : Tendsto (fun n => lift (Q (σ n)) p.1 p.2 - zeroExtension q p)
          atTop (𝓝 (zeroExtension q p - zeroExtension q p)) := hp.sub tendsto_const_nhds
      simpa only [sub_self, abs_zero, zero_pow hm] using hz.abs.pow m)
  simpa only [integral_zero] using hconv

end Mettapedia.FluidDynamics.NavierStokes.CIVScalarAxisLimit
