import MettapediaNS.CIVRawScalarSources
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Constructed coordinate extensions away from the axis

After fixing a positive radial-energy threshold, a common smooth cutoff
extends actual signed-radius observations into globally smooth energy
profiles. They reconstruct the same observations on a neighbourhood
where radial energy exceeds that threshold. This supplies the existing
lifted calculus locally, without postulating smooth square-root
composition at the axis or uniform cutoff-dependent derivative bounds.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section

namespace Mettapedia.FluidDynamics.NavierStokes.CIVOffAxisProfiles

open Set Filter Function MeasureTheory
open _root_.NavierStokes.AxisymmetricFields (Profile ProfilePoint)
open CIVCirculation CIVPotentialLift CIVRawScalarSources
open scoped Topology ContDiff

/-- Compact support disjoint from the axis supplies a strict positive
threshold. Thus the adapter adds no quantitative separation hypothesis
beyond an actual compact off-axis test. -/
theorem exists_threshold {K : Set (ℝ × LiftSpace)} (hK : IsCompact K)
    (hr : ∀ p ∈ K, 0 < ‖p.2.1‖) :
    ∃ a : ℝ, 0 < a ∧ ∀ p ∈ K, a < ‖p.2.1‖ ^ 2 / 2 := by
  by_cases hn : K.Nonempty
  · have he : Continuous (fun p : ℝ × LiftSpace => ‖p.2.1‖ ^ 2 / 2) :=
      (((continuous_fst.comp continuous_snd).norm).pow 2).div_const 2
    obtain ⟨p, hp, hmin⟩ := hK.exists_isMinOn hn he.continuousOn
    have hpos : 0 < ‖p.2.1‖ ^ 2 / 2 := div_pos (sq_pos_of_pos (hr p hp)) (by norm_num)
    refine ⟨(‖p.2.1‖ ^ 2 / 2) / 2, half_pos hpos, fun z hz => ?_⟩
    exact (half_lt_self hpos).trans_le (hmin hz)
  · exact ⟨1, zero_lt_one, fun p hp => False.elim (hn ⟨p, hp⟩)⟩

/-- A common threshold is used for every field of a fixed test. -/
def energyExtension (a : ℝ) (f : Profile) : Profile := fun p =>
  Real.smoothTransition (2 * p.2.1 / a - 1) * f (p.1, (Real.sqrt (2 * p.2.1), p.2.2))

theorem energyExtension_zero {a : ℝ} (ha : 0 < a) (f : Profile) {p : ProfilePoint}
    (hp : p.2.1 ≤ a / 2) : energyExtension a f p = 0 := by
  have harg : 2 * p.2.1 / a - 1 ≤ 0 := by
    have hh : 2 * p.2.1 ≤ a := by linarith
    have hd := (div_le_one ha).mpr hh
    linarith
  simp only [energyExtension, Real.smoothTransition.zero_of_nonpos harg, zero_mul]

theorem energyExtension_eq {a : ℝ} (ha : 0 < a) (f : Profile) {p : ProfilePoint}
    (hp : a ≤ p.2.1) :
    energyExtension a f p = f (p.1, (Real.sqrt (2 * p.2.1), p.2.2)) := by
  have harg : 1 ≤ 2 * p.2.1 / a - 1 := by
    have hd : 2 ≤ 2 * p.2.1 / a := (le_div_iff₀ ha).mpr (by linarith)
    linarith
  simp only [energyExtension, Real.smoothTransition.one_of_one_le harg, one_mul]

/-- The square root is differentiated only at strictly positive energy.
Near every nonpositive energy the constructed extension is identically zero. -/
theorem energyExtension_smooth {a : ℝ} (ha : 0 < a) {f : Profile} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (energyExtension a f) := by
  change ProfilePoint → ℝ at f
  apply contDiff_iff_contDiffAt.mpr
  intro p
  by_cases hs : 0 < p.2.1
  · have hroot : ContDiffAt ℝ ∞ (fun q : ProfilePoint => Real.sqrt (2 * q.2.1)) p :=
      (contDiffAt_const.mul contDiffAt_snd.fst).sqrt (by positivity)
    have hm : ContDiffAt ℝ ∞ (fun q : ProfilePoint =>
        (q.1, (Real.sqrt (2 * q.2.1), q.2.2))) p :=
      contDiffAt_fst.prodMk (hroot.prodMk contDiffAt_snd.snd)
    exact (Real.smoothTransition.contDiff.contDiffAt.comp p (by fun_prop)).mul
      (hf.contDiffAt.comp p hm)
  · have hs' : p.2.1 < a / 2 := by linarith [not_lt.mp hs]
    have hc : Continuous (fun q : ProfilePoint => q.2.1) := continuous_snd.fst
    have hn : ∀ᶠ q : ProfilePoint in 𝓝 p, q.2.1 < a / 2 :=
      hc.continuousAt.preimage_mem_nhds (isOpen_Iio.mem_nhds hs')
    have he : energyExtension a f =ᶠ[𝓝 p] fun _ => 0 :=
      hn.mono (fun _ h => energyExtension_zero ha f h.le)
    exact contDiffAt_const.congr_of_eventuallyEq he

/-- Exact reconstruction on the positive-radius part where the cutoff
is already constant one. -/
theorem plane_energyExtension_eq {a : ℝ} (ha : 0 < a) (f : Profile)
    {p : ProfilePoint} (hR : 0 ≤ p.2.1) (hs : a ≤ p.2.1 ^ 2 / 2) :
    uncurry (planeLift (energyExtension a f)) p = f p := by
  rw [show uncurry (planeLift (energyExtension a f)) p =
    energyExtension a f (planePoint p.1 p.2) from rfl, energyExtension_eq ha f hs]
  have hr : Real.sqrt (2 * (p.2.1 ^ 2 / 2)) = p.2.1 := by
    rw [show 2 * (p.2.1 ^ 2 / 2) = p.2.1 ^ 2 by ring, Real.sqrt_sq_eq_abs, abs_of_nonneg hR]
  simp only [planePoint, hr, Prod.eta]

/-- A strict threshold supplies neighbourhood agreement, retaining
every actual derivative needed by momentum and weak source matching. -/
theorem plane_energyExtension_eventuallyEq {a : ℝ} (ha : 0 < a) (f : Profile)
    {p : ProfilePoint} (hR : 0 < p.2.1) (hs : a < p.2.1 ^ 2 / 2) :
    uncurry (planeLift (energyExtension a f)) =ᶠ[𝓝 p] f := by
  have hnR : ∀ᶠ q : ProfilePoint in 𝓝 p, 0 < q.2.1 :=
    (show Continuous (fun q : ProfilePoint => q.2.1) from continuous_snd.fst).continuousAt.preimage_mem_nhds
      (Ioi_mem_nhds hR)
  have hcont : Continuous (fun q : ProfilePoint => q.2.1 ^ 2 / 2) :=
    (continuous_snd.fst.pow 2).div_const 2
  have hns : ∀ᶠ q : ProfilePoint in 𝓝 p, a < q.2.1 ^ 2 / 2 :=
    hcont.continuousAt.preimage_mem_nhds (isOpen_Ioi.mem_nhds hs)
  filter_upwards [hnR, hns] with q hqR hqs
  exact plane_energyExtension_eq ha f hqR.le hqs.le

/-- The same extension reconstructs actual lifted observations. Only
continuity of the radius map is used to transport this neighbourhood. -/
theorem lift_energyExtension_eventuallyEq {a : ℝ} (ha : 0 < a) (f : Profile)
    {p : ℝ × LiftSpace} (hs : a < ‖p.2.1‖ ^ 2 / 2) :
    uncurry (lift (energyExtension a f)) =ᶠ[𝓝 p] rawLift f := by
  have hR : 0 < ‖p.2.1‖ := by
    by_contra hn
    have hz : ‖p.2.1‖ = 0 := le_antisymm (not_lt.mp hn) (norm_nonneg _)
    rw [hz] at hs
    norm_num at hs
    linarith
  have he := plane_energyExtension_eventuallyEq ha f (p := (p.1, (‖p.2.1‖, p.2.2))) hR hs
  let m : (ℝ × LiftSpace) → ProfilePoint := fun q => (q.1, (‖q.2.1‖, q.2.2))
  have hm : Continuous m :=
    continuous_fst.prodMk ((continuous_fst.comp continuous_snd).norm.prodMk
      (continuous_snd.comp continuous_snd))
  have ht : Tendsto m (𝓝 p) (𝓝 (p.1, (‖p.2.1‖, p.2.2))) := hm.continuousAt.tendsto
  have hh := he.comp_tendsto ht
  exact hh

end Mettapedia.FluidDynamics.NavierStokes.CIVOffAxisProfiles
