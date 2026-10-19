import MettapediaNS.CIVRawScalarCompactness
import MettapediaNS.CIVScalarAxisLimit

/-!
# Strong convergence of the same raw scalar through the axis

Compact-uniform convergence away from the axis and the original scalar
bound up to the axis give strong local convergence for every positive
integer power of the error. A finite early prefix enters only a compact
dominating bound. The limit retains the sharper eventual bound and is an
L2 test for weak drift observations. The axis is a null set; continuity
of the limiting scalar there is neither assumed nor concluded.
-/

set_option autoImplicit false
noncomputable section

namespace Mettapedia.FluidDynamics.NavierStokes.CIVRawScalarAxisLimit

open Set Filter Function MeasureTheory
open _root_.NavierStokes.AxisymmetricFields (Profile)
open CIVPotentialLift CIVRawScalarSources CIVScalarCompactness CIVWeakFieldLimit
open CIVScalarAxisLimit (zeroExtension measurable_zeroExtension ae_off_axis)
open scoped Topology ContDiff NNReal

theorem ae_tendsto_zeroExtension {T : ℝ} {Q : ℕ → Profile}
    {q : C(AncientDomain T, ℝ)} {σ : ℕ → ℕ}
    (hlim : ∀ S, IsCompact S →
      TendstoUniformlyOn (fun n p => rawLift (Q (σ n)) p.1) q atTop S)
    {K : Set (ℝ × LiftSpace)} (hK : IsCompact K) (hKT : ∀ p ∈ K, p.1 ≤ T) :
    ∀ᵐ p ∂volume.restrict K,
      Tendsto (fun n => rawLift (Q (σ n)) p) atTop (𝓝 (zeroExtension q p)) := by
  filter_upwards [ae_restrict_of_ae ae_off_axis, ae_restrict_mem hK.measurableSet] with p hp hk
  let a : AncientDomain T := ⟨p, hKT p hk, hp⟩
  have ha := (hlim {a} isCompact_singleton).tendsto_at (mem_singleton a)
  simpa [zeroExtension, hKT p hk, hp, a] using ha

/-- The same limit retains the original eventual essential bound,
including on compact sets crossing the null axis. -/
theorem ae_abs_le_zeroExtension {T : ℝ} {Q : ℕ → Profile}
    {q : C(AncientDomain T, ℝ)} {σ : ℕ → ℕ} (hσ : StrictMono σ)
    (hlim : ∀ S, IsCompact S →
      TendstoUniformlyOn (fun n p => rawLift (Q (σ n)) p.1) q atTop S)
    {K : Set (ℝ × LiftSpace)} (hK : IsCompact K) (hKT : ∀ p ∈ K, p.1 ≤ T)
    (M : ℝ≥0) (hb : ∀ᶠ n in atTop, ∀ p ∈ K, |rawLift (Q n) p| ≤ M) :
    ∀ᵐ p ∂volume.restrict K, |zeroExtension q p| ≤ M := by
  filter_upwards [ae_tendsto_zeroExtension hlim hK hKT,
    ae_restrict_mem hK.measurableSet] with p hp hk
  have hbound : ∀ᶠ n in atTop, |rawLift (Q (σ n)) p| ≤ M :=
    (hσ.tendsto_atTop.eventually hb).mono (fun n hn => hn p hk)
  exact le_of_tendsto hp.abs hbound

/-- The sharp bound makes this SAME scalar an L2 test for the common
weak-drift extraction. -/
theorem memLp_zeroExtension {T : ℝ} {Q : ℕ → Profile}
    {q : C(AncientDomain T, ℝ)} {σ : ℕ → ℕ} (hσ : StrictMono σ)
    (hlim : ∀ S, IsCompact S →
      TendstoUniformlyOn (fun n p => rawLift (Q (σ n)) p.1) q atTop S)
    {K : Set (ℝ × LiftSpace)} (hK : IsCompact K) (hKT : ∀ p ∈ K, p.1 ≤ T)
    (M : ℝ≥0) (hb : ∀ᶠ n in atTop, ∀ p ∈ K, |rawLift (Q n) p| ≤ M) :
    MemLp (zeroExtension q) 2 (volume.restrict K) := by
  let : IsFiniteMeasure (volume.restrict K) := isFiniteMeasure_restrict.mpr hK.measure_lt_top.ne
  apply MemLp.of_bound (measurable_zeroExtension q).aestronglyMeasurable.restrict (M : ℝ)
  simpa only [Real.norm_eq_abs] using ae_abs_le_zeroExtension hσ hlim hK hKT M hb

/-- Original eventual scalar bounds and actual off-axis convergence
control every positive integer moment of the error, even on compact
sets crossing the axis. No coordinate extension is used in the error. -/
theorem tendsto_integral_pow_error {T : ℝ} {Q : ℕ → Profile}
    (hQ : ∀ n, ContDiff ℝ ∞ (Q n)) {q : C(AncientDomain T, ℝ)} {σ : ℕ → ℕ}
    (hlim : ∀ S, IsCompact S →
      TendstoUniformlyOn (fun n p => rawLift (Q (σ n)) p.1) q atTop S)
    {K : Set (ℝ × LiftSpace)} (hK : IsCompact K) (hKT : ∀ p ∈ K, p.1 ≤ T)
    (M : ℝ≥0) (hb : ∀ᶠ n in atTop, ∀ p ∈ K, |rawLift (Q n) p| ≤ M)
    (m : ℕ) (hm : m ≠ 0) :
    Tendsto (fun n => ∫ p in K, |rawLift (Q (σ n)) p - zeroExtension q p| ^ m)
      atTop (𝓝 0) := by
  obtain ⟨P, hP⟩ := exists_uniform_bound_of_eventual hK
    (fun n => (rawLift_continuous (hQ n).continuous).continuousOn) M hb
  let ν := (volume : Measure (ℝ × LiftSpace)).restrict K
  let : IsFiniteMeasure ν := isFiniteMeasure_restrict.mpr hK.measure_lt_top.ne
  have hmeas (n : ℕ) : AEStronglyMeasurable (rawLift (Q (σ n))) ν :=
    (rawLift_continuous (hQ (σ n)).continuous).aestronglyMeasurable
  have hpoint : ∀ᵐ p ∂ν, Tendsto (fun n => rawLift (Q (σ n)) p) atTop (𝓝 (zeroExtension q p)) :=
    ae_tendsto_zeroExtension hlim hK hKT
  have hqm : AEStronglyMeasurable (zeroExtension q) ν :=
    (measurable_zeroExtension q).aestronglyMeasurable.restrict
  have hqb : ∀ᵐ p ∂ν, |zeroExtension q p| ≤ P := by
    filter_upwards [hpoint, ae_restrict_mem hK.measurableSet] with p hp hk
    exact le_of_tendsto hp.abs (Eventually.of_forall fun n => hP (σ n) p hk)
  have hconv := tendsto_integral_of_dominated_convergence
    (μ := ν) (F := fun n p => |rawLift (Q (σ n)) p - zeroExtension q p| ^ m)
    (f := fun _ => (0 : ℝ)) (fun _ => (2 * (P : ℝ)) ^ m)
    (fun n => by
      convert ((hmeas n).sub hqm).norm.pow m using 1 <;> rfl)
    (integrable_const _) (by
      intro n
      filter_upwards [hqb, ae_restrict_mem hK.measurableSet] with p hp hk
      have he : |rawLift (Q (σ n)) p - zeroExtension q p| ≤ 2 * P := by
        have hh := abs_sub (rawLift (Q (σ n)) p) (zeroExtension q p)
        linarith [hP (σ n) p hk]
      simp only [Real.norm_eq_abs, abs_pow, abs_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) he _) (by
      filter_upwards [hpoint] with p hp
      have hz : Tendsto (fun n => rawLift (Q (σ n)) p - zeroExtension q p) atTop
          (𝓝 (zeroExtension q p - zeroExtension q p)) := hp.sub tendsto_const_nhds
      simpa only [sub_self, abs_zero, zero_pow hm] using hz.abs.pow m)
  simpa only [integral_zero] using hconv

end Mettapedia.FluidDynamics.NavierStokes.CIVRawScalarAxisLimit
