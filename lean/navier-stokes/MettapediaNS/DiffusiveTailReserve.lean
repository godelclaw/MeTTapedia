import MettapediaNS.FullEnergyParentReserve
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Diffusive tail payment and an original entry horizon

The scalar stock `2 S³ sqrt E Z sqrt Z` pays radial-gradient diffusion
when kinetic energy obeys `E' = -2 ν Z`, enstrophy obeys `Z' ≤ -ν L`,
and `D ≤ 4 S³ Z sqrt Z sqrt L`. Its negative square remainder is explicit.
The analytic NS identification and the small critical-product bootstrap
are recorded in the accompanying lab; they are not assumed proved here.

The final theorem is a literal whole-space NS adapter: an evolution that
exists to the stated original-energy horizon has an interior time with
small energy-enstrophy product. It uses the actual NS kinetic derivative,
not an assumed scalar ledger. It does not construct existence to that time.
-/

set_option autoImplicit false
noncomputable section

namespace Mettapedia.FluidDynamics.NavierStokes.DiffusiveTailReserve

open Set MeasureTheory

def stock (S E Z : ℝ) : ℝ := 2 * S ^ 3 * Real.sqrt E * Z * Real.sqrt Z

def stockRate (S E Z E' Z' : ℝ) : ℝ :=
  S ^ 3 * Real.sqrt Z / Real.sqrt E * (Z * E' + 3 * E * Z')

theorem stock_nonneg (S E Z : ℝ) (hS : 0 ≤ S) (hZ : 0 ≤ Z) :
    0 ≤ stock S E Z := by
  unfold stock
  positivity

theorem stock_derivative (S t : ℝ) (E Z : ℝ → ℝ) (E' Z' : ℝ)
    (hE : 0 < E t) (hZ : 0 < Z t)
    (hdE : HasDerivAt E E' t) (hdZ : HasDerivAt Z Z' t) :
    HasDerivAt (fun s ↦ stock S (E s) (Z s))
      (stockRate S (E t) (Z t) E' Z') t := by
  have h := (((hdE.sqrt (ne_of_gt hE)).const_mul (2 * S ^ 3)).mul hdZ).mul
    (hdZ.sqrt (ne_of_gt hZ))
  apply h.congr_deriv
  dsimp [stockRate]
  have he := ne_of_gt (Real.sqrt_pos.2 hE)
  have hz := ne_of_gt (Real.sqrt_pos.2 hZ)
  field_simp
  rw [Real.sq_sqrt hE.le, Real.sq_sqrt hZ.le]
  ring

/-- The square remainder retains both kinds of viscous payment. -/
theorem stock_payment (S ν E Z L D E' Z' : ℝ)
    (hS : 0 ≤ S) (hν : 0 ≤ ν) (hE : 0 < E) (_hZ : 0 ≤ Z) (hL : 0 ≤ L)
    (hdE : E' = -2 * ν * Z) (hdZ : Z' ≤ -ν * L)
    (hD : D ≤ 4 * S ^ 3 * Z * Real.sqrt Z * Real.sqrt L) :
    stockRate S E Z E' Z' + ν * D ≤ 0 := by
  have he : 0 < Real.sqrt E := Real.sqrt_pos.2 hE
  let factor : ℝ := S ^ 3 * Real.sqrt Z / Real.sqrt E
  have hf : 0 ≤ factor := by unfold factor; positivity
  have hb := mul_le_mul_of_nonneg_left hdZ (show 0 ≤ 3 * E by positivity)
  have hr := mul_le_mul_of_nonneg_left
    (show Z * E' + 3 * E * Z' ≤ -2 * ν * Z ^ 2 - 3 * E * ν * L by
      rw [hdE]; nlinarith only [hb]) hf
  have hdiff := mul_le_mul_of_nonneg_left hD hν
  have hsquare : -2 * ν * Z ^ 2 - 3 * E * ν * L +
      4 * ν * Z * Real.sqrt E * Real.sqrt L ≤ 0 := by
    have hsq := mul_nonneg hν (sq_nonneg (Z - Real.sqrt E * Real.sqrt L))
    have hel := mul_nonneg hν (mul_nonneg hE.le hL)
    have hprod : (Real.sqrt E * Real.sqrt L) ^ 2 = E * L := by
      rw [mul_pow, Real.sq_sqrt hE.le, Real.sq_sqrt hL]
    have hident : (Z - Real.sqrt E * Real.sqrt L) ^ 2 =
        Z ^ 2 - 2 * Z * Real.sqrt E * Real.sqrt L + E * L := by
      calc _ = Z ^ 2 - 2 * Z * (Real.sqrt E * Real.sqrt L) +
          (Real.sqrt E * Real.sqrt L) ^ 2 := by ring
        _ = _ := by rw [hprod]; ring
    rw [hident] at hsq
    nlinarith only [hsq, hel]
  have hpaid := mul_le_mul_of_nonneg_left hsquare hf
  have hid : factor * (4 * ν * Z * Real.sqrt E * Real.sqrt L) =
      ν * (4 * S ^ 3 * Z * Real.sqrt Z * Real.sqrt L) := by
    dsimp [factor]
    field_simp
  change factor * (Z * E' + 3 * E * Z') + ν * D ≤ 0
  rw [mul_add, hid] at hpaid
  linarith only [hr, hdiff, hpaid]

/-- The differentiable-excess identity consumes the same paid diffusion;
its weight is at most one. The actual NS identity is analytic. -/
theorem signed_tail_payment (ν R' D w : ℝ) (hν : 0 ≤ ν) (hD : 0 ≤ D)
    (hw : w ≤ 1) (hpaid : R' + ν * D ≤ 0) :
    (2 / 5 : ℝ) * (R' + ν * w * D) ≤ 0 := by
  have hm := mul_nonneg (mul_nonneg hν hD) (sub_nonneg.mpr hw)
  nlinarith only [hm, hpaid]

def entryHorizon (ν m E0 : ℝ) : ℝ := E0 ^ 2 / (ν * m)

theorem entryHorizon_pos (ν m E0 : ℝ) (hν : 0 < ν) (hm : 0 < m) (hE : 0 < E0) :
    0 < entryHorizon ν m E0 := by
  unfold entryHorizon
  positivity

/-- Conditional on existing to the original horizon, the energy law forces
an interior time with enstrophy at most `m / (2 E(0))`. -/
theorem exists_low_enstrophy (ν m T : ℝ) (E Z : ℝ → ℝ)
    (hν : 0 < ν) (hm : 0 < m) (hE : 0 < E 0)
    (hT : T = entryHorizon ν m (E 0))
    (hc : ContinuousOn E (Icc 0 T))
    (hd : ∀ t ∈ Ioo 0 T, HasDerivAt E (-2 * ν * Z t) t)
    (hEnd : 0 ≤ E T) :
    ∃ t ∈ Ioo 0 T, Z t ≤ m / (2 * E 0) := by
  have ht : 0 < T := by rw [hT]; exact entryHorizon_pos ν m (E 0) hν hm hE
  obtain ⟨t, hti, hrate⟩ := exists_hasDerivAt_eq_slope E (fun t ↦ -2 * ν * Z t) ht hc hd
  refine ⟨t, hti, ?_⟩
  simp only [sub_zero] at hrate
  have heq : 2 * ν * Z t * T = E 0 - E T := by
    have h := (eq_div_iff (ne_of_gt ht)).mp hrate
    nlinarith only [h]
  have hbound : 2 * ν * Z t * T ≤ E 0 := by linarith only [heq, hEnd]
  rw [le_div_iff₀ (show 0 < 2 * E 0 by positivity)]
  rw [hT, entryHorizon] at hbound
  have hmul := (div_le_iff₀ (mul_pos hν hm)).mp
    (show (2 * ν * Z t * (E 0) ^ 2) / (ν * m) ≤ E 0 by
      simpa only [mul_div_assoc] using hbound)
  have hcancel : 2 * Z t * E 0 ≤ m := by
    apply le_of_mul_le_mul_right (a := ν * E 0) _ (mul_pos hν hE)
    nlinarith only [hmul]
  nlinarith only [hcancel]

open EulerSmoothLimit EulerLpTranslation EulerLpTranslation.SmoothL2Field
  EulerContinuousTimeIntegral EulerVolterraConvolution WholeSpaceViscousFlow WholeSpaceOrderEnergy

/-- A literal unforced NS history has a safe-sized product before the
original horizon, provided that history exists to the horizon. -/
theorem actual_original_entry {ν T : ℝ} {hT : 0 ≤ T}
    (U : NSEvolution ν T hT) (hν : 0 < ν) (m : ℝ) (hm : 0 < m)
    (hE0 : 0 < orderEnergy 0 (U.velocity ⟨0, le_rfl, hT⟩))
    (horizon : T = entryHorizon ν m (orderEnergy 0 (U.velocity ⟨0, le_rfl, hT⟩))) :
    ∃ t : Icc (0 : ℝ) T, 0 < (t : ℝ) ∧ (t : ℝ) < T ∧
      orderEnergy 0 (U.velocity t) * orderEnergy 1 (U.velocity t) ≤ m / 2 := by
  let E := extendPath T hT (U.orderEnergyPath 0)
  let Z := extendPath T hT (U.orderEnergyPath 1)
  have hz0 : E 0 = orderEnergy 0 (U.velocity ⟨0, le_rfl, hT⟩) := by
    simp only [E, extendPath, NSEvolution.orderEnergyPath, ContinuousMap.coe_mk,
      projIcc_of_mem hT (show (0 : ℝ) ∈ Icc 0 T from ⟨le_rfl, hT⟩)]
  have hd (s : ℝ) (hs : s ∈ Ioo 0 T) : HasDerivAt E (-2 * ν * Z s) s := by
    have h := (U.orderEnergy_hasDerivWithinAt 0 ⟨s, hs.1.le, hs.2.le⟩).hasDerivAt
      (Icc_mem_nhds hs.1 hs.2)
    rw [FullEnergyParentReserve.actual_kinetic_rate] at h
    simpa only [E, Z, extendPath, NSEvolution.orderEnergyPath, ContinuousMap.coe_mk,
      projIcc_of_mem hT (show s ∈ Icc 0 T from ⟨hs.1.le, hs.2.le⟩)] using h
  obtain ⟨s, hs, hlow⟩ := exists_low_enstrophy ν m T E Z hν hm (by rwa [hz0])
    (by rwa [hz0]) ((U.orderEnergyPath 0).continuous.comp continuous_projIcc).continuousOn
    hd (orderEnergy_nonneg 0 _)
  let si : Icc (0 : ℝ) T := ⟨s, hs.1.le, hs.2.le⟩
  have hzs : Z s = orderEnergy 1 (U.velocity si) := by
    simp only [Z, extendPath, NSEvolution.orderEnergyPath, ContinuousMap.coe_mk,
      projIcc_of_mem hT si.property, si]
  rw [hzs, hz0] at hlow
  have he := U.orderEnergy_zero_le hν.le si
  have hzn := orderEnergy_nonneg 1 (U.velocity si)
  have hfirst := mul_le_mul_of_nonneg_right he hzn
  have hsecond := mul_le_mul_of_nonneg_left hlow hE0.le
  have hid : orderEnergy 0 (U.velocity ⟨0, le_rfl, hT⟩) *
      (m / (2 * orderEnergy 0 (U.velocity ⟨0, le_rfl, hT⟩))) = m / 2 := by
    field_simp
  rw [hid] at hsecond
  exact ⟨si, hs.1, hs.2, hfirst.trans hsecond⟩

end Mettapedia.FluidDynamics.NavierStokes.DiffusiveTailReserve
