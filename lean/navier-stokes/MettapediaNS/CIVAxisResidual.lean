-- Copyright (c) 2026 Scott Armstrong and Vlad Vicol.
-- Released under Apache 2.0 license; see ../licenses/CIVAxisymmetric-LICENSE.
import MettapediaNS.CIVAxisCutoff
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Uniform adjoint residual near the actual lifted axis

Adapted from Armstrong--Vicol, `CIV/Zoom/FiniteResidual.lean` and
`FiniteAxisCutoff.lean` at revision
https://github.com/scottnarmstrong/CIVAxisymmetric/tree/9f539dc7bf7ddd414d3ef81df539e1bef229f681/CIV/Zoom

Modifications: time-first Euclidean R4 x R, actual directional derivatives,
positive adjoint convention, Haar volume of a radial ball, and the lane's
literal tested scalar integrand. The drift divergence is retained.
No derivative of the scalar, drift, or force is part of the final price.
-/

set_option autoImplicit false
noncomputable section

namespace Mettapedia.FluidDynamics.NavierStokes.CIVAxisResidual

open Set Filter Function MeasureTheory Metric
open CIVPotentialLift CIVPartialDiffusion CIVRawLiftEquation CIVAxisCutoff
open scoped Topology ContDiff

/-- The surviving scalar pairing, with its actual divergence correction. -/
def pairing (q : Point → ℝ) (b : Point → LiftSpace) (d : Point → ℝ)
    (Φ : Point → ℝ) : Point → ℝ := jointWeakIntegrand 0 q (fun _ => 0) b d Φ

theorem pairing_eq (q : Point → ℝ) (b : Point → LiftSpace) (d : Point → ℝ)
    (Φ : Point → ℝ) (p : Point) :
    pairing q b d Φ p = q p * (directional (1, 0) Φ p +
      fderiv ℝ Φ p (0, b p) + d p * Φ p +
      partialLaplacian (fun j => (0, radialDirection j)) Φ p) := by
  simp only [pairing, jointWeakIntegrand, zero_pow (by decide : (2 : ℕ) ≠ 0),
    zero_mul, add_zero, sub_zero]

theorem pairing_zero {Φ : Point → ℝ} {p : Point} (hp : p ∉ tsupport Φ)
    (q : Point → ℝ) (b : Point → LiftSpace) (d : Point → ℝ) : pairing q b d Φ p = 0 :=
  jointWeakIntegrand_zero hp 0 q (fun _ => 0) b d

/-- Only the fixed test is differentiated twice. -/
theorem second_directional_abs_le {Φ : Point → ℝ} (hΦ : ContDiff ℝ 2 Φ)
    (p : Point) {v : Point} (hv : ‖v‖ ≤ 1) :
    |directional v (directional v Φ) p| ≤ ‖iteratedFDeriv ℝ 2 Φ p‖ := by
  have hD : ContDiff ℝ 1 (fderiv ℝ Φ) := hΦ.fderiv_right (by norm_num)
  have hh : HasFDerivAt (fun z => fderiv ℝ Φ z v)
      ((fderiv ℝ (fderiv ℝ Φ) p).flip v) p := by
    have h := (hD.differentiable (by norm_num) p).hasFDerivAt.clm_apply (hasFDerivAt_const v p)
    simpa using h
  change |fderiv ℝ (fun z => fderiv ℝ Φ z v) p v| ≤ _
  rw [hh.fderiv, ContinuousLinearMap.flip_apply, ← Real.norm_eq_abs,
    ← norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_one]
  calc
    _ ≤ ‖fderiv ℝ (fderiv ℝ Φ) p v‖ * ‖v‖ := ContinuousLinearMap.le_opNorm _ _
    _ ≤ ‖fderiv ℝ (fderiv ℝ Φ) p‖ * ‖v‖ * ‖v‖ :=
      mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
    _ ≤ ‖fderiv ℝ (fderiv ℝ Φ) p‖ * 1 * 1 := by gcongr
    _ = _ := by ring

/-- Four unit radial directions contribute the factor four. This is
radial diffusion only, rather than a five-dimensional full Laplacian. -/
theorem radial_laplacian_abs_le {Φ : Point → ℝ} (hΦ : ContDiff ℝ 2 Φ) (p : Point) :
    |partialLaplacian (fun j => (0, radialDirection j)) Φ p| ≤
      4 * ‖iteratedFDeriv ℝ 2 Φ p‖ := by
  unfold partialLaplacian
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _j : Fin 4, ‖iteratedFDeriv ℝ 2 Φ p‖ := by
      apply Finset.sum_le_sum
      intro j _
      apply second_directional_abs_le hΦ
      simp [radialDirection]
    _ = _ := by simp

/-- The complete adjoint keeps d times Phi. No sign or cancellation of
the physical stretching is assumed for this local residual bound. -/
theorem adjoint_abs_le {Φ : Point → ℝ} (hΦ : ContDiff ℝ 2 Φ) (p : Point)
    (b : LiftSpace) (d : ℝ) :
    |directional (1, 0) Φ p + fderiv ℝ Φ p (0, b) + d * Φ p +
      partialLaplacian (fun j => (0, radialDirection j)) Φ p| ≤
        (1 + ‖b‖) * ‖iteratedFDeriv ℝ 1 Φ p‖ +
          |d| * ‖iteratedFDeriv ℝ 0 Φ p‖ + 4 * ‖iteratedFDeriv ℝ 2 Φ p‖ := by
  have ht : |directional (1, 0) Φ p| ≤ ‖fderiv ℝ Φ p‖ := by
    simpa [directional, Prod.norm_def] using (fderiv ℝ Φ p).le_opNorm ((1, 0) : Point)
  have hb : |fderiv ℝ Φ p (0, b)| ≤ ‖fderiv ℝ Φ p‖ * ‖b‖ := by
    simpa [Prod.norm_def] using (fderiv ℝ Φ p).le_opNorm ((0, b) : Point)
  have hd : |d * Φ p| = |d| * ‖Φ p‖ := by rw [abs_mul, Real.norm_eq_abs]
  rw [norm_iteratedFDeriv_one, norm_iteratedFDeriv_zero]
  calc
    _ ≤ |directional (1, 0) Φ p| + |fderiv ℝ Φ p (0, b)| + |d * Φ p| +
        |partialLaplacian (fun j => (0, radialDirection j)) Φ p| :=
      (abs_add_le _ _).trans (add_le_add
        ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)) le_rfl)
    _ ≤ ‖fderiv ℝ Φ p‖ + ‖fderiv ℝ Φ p‖ * ‖b‖ + |d| * ‖Φ p‖ +
        4 * ‖iteratedFDeriv ℝ 2 Φ p‖ := by
      rw [hd]
      exact add_le_add (add_le_add (add_le_add ht hb) le_rfl) (radial_laplacian_abs_le hΦ p)
    _ = _ := by ring

theorem pairing_integrable {q d : Point → ℝ} {b : Point → LiftSpace}
    (hq : Continuous q) (hb : Continuous b) (hd : Continuous d)
    {Φ : Point → ℝ} (hΦ : ContDiff ℝ ∞ Φ) (hc : HasCompactSupport Φ) :
    Integrable (pairing q b d Φ) volume := by
  have ht : Continuous (directional ((1, 0) : Point) Φ) := (directional_smooth hΦ _).continuous
  have hv : Continuous (fun p => fderiv ℝ Φ p (0, b p)) :=
    (hΦ.continuous_fderiv (by simp)).clm_apply (continuous_const.prodMk hb)
  have hl := (partialLaplacian_smooth hΦ (fun j => (0, radialDirection j))).continuous
  have he : pairing q b d Φ = fun p => q p * (directional (1, 0) Φ p +
      fderiv ℝ Φ p (0, b p) + d p * Φ p +
      partialLaplacian (fun j => (0, radialDirection j)) Φ p) := funext (pairing_eq q b d Φ)
  have hcont : Continuous (pairing q b d Φ) := by
    rw [he]
    exact hq.mul (((ht.add hv).add (hd.mul hΦ.continuous)).add hl)
  apply hcont.integrable_of_hasCompactSupport
  apply HasCompactSupport.of_support_subset_isCompact hc.isCompact
  intro p hp
  by_contra hn
  exact hp (pairing_zero hn q b d)

/-- A tube contains only a four-dimensional radial ball and bounded
physical time and axial intervals. Its Haar volume is computed directly. -/
def axisTube (ε r : ℝ) : Set Point :=
  Icc (-r) r ×ˢ (closedBall (0 : Radial) (2 * ε) ×ˢ Icc (-r) r)

def unitVolume : ℝ := (volume (closedBall (0 : Radial) 1)).toReal

theorem unitVolume_nonneg : 0 ≤ unitVolume := ENNReal.toReal_nonneg

theorem axisTube_compact (ε r : ℝ) : IsCompact (axisTube ε r) :=
  isCompact_Icc.prod ((isCompact_closedBall (0 : Radial) (2 * ε)).prod isCompact_Icc)

theorem volume_axisTube (ε r : ℝ) (hε : 0 ≤ ε) (hr : 0 ≤ r) :
    (volume (axisTube ε r)).toReal = (2 * ε) ^ 4 * (2 * r) * (2 * r) * unitVolume := by
  have hball : (volume (closedBall (0 : Radial) (2 * ε))).toReal = (2 * ε) ^ 4 * unitVolume := by
    rw [Measure.addHaar_closedBall' volume (0 : Radial) (by positivity), ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (by positivity)]
    simp [unitVolume, Radial]
  unfold axisTube
  rw [Measure.volume_eq_prod, Measure.prod_prod, Measure.volume_eq_prod, Measure.prod_prod,
    Real.volume_Icc, ENNReal.toReal_mul, ENNReal.toReal_mul, hball,
    ENNReal.toReal_ofReal (by linarith)]
  ring

/-- A bounded pairing supported in a finite-volume set has this exact
integral price; integrability is established separately for the real fields. -/
theorem integral_abs_le_on_support {S : Set Point} (hS : volume S < ⊤)
    {g : Point → ℝ} {Q : ℝ} (h0 : ∀ p, p ∉ S → g p = 0)
    (hQ : ∀ p ∈ S, |g p| ≤ Q) : |∫ p, g p| ≤ Q * (volume S).toReal := by
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero h0, ← Real.norm_eq_abs]
  exact norm_setIntegral_le_of_norm_le_const hS fun p hp => by
    rw [Real.norm_eq_abs]
    exact hQ p hp

/-- This constant contains no cutoff scale and no derivative of a
fluid field. The fixed radial unit-ball volume is finite. -/
def nearConstant (M A C r : ℝ) : ℝ :=
  256 * M * (2 * M + 5) * A * C * r ^ 2 * unitVolume

theorem nearConstant_nonneg {M A C : ℝ} (hM : 0 ≤ M) (hA : 0 ≤ A) (hC : 0 ≤ C) (r : ℝ) :
    0 ≤ nearConstant M A C r := by
  unfold nearConstant
  have hv := unitVolume_nonneg
  positivity

/-- The complete near-axis adjoint residual is O(epsilon squared).
The same local bound M pays q, b and its NONZERO divergence d. -/
theorem near_axis_pairing_abs_le {K : Set Point} {r : ℝ} (hr : 0 ≤ r)
    (hKr : ∀ p ∈ K, ‖p‖ ≤ r) {q d : Point → ℝ} {b : Point → LiftSpace}
    (hq : Continuous q) (hb : Continuous b) (hd : Continuous d) {M : ℝ} (hM : 0 ≤ M)
    (hbd : ∀ p ∈ K, |q p| ≤ M ∧ ‖b p‖ ≤ M ∧ |d p| ≤ M)
    {Φ : Point → ℝ} (hΦ : ContDiff ℝ ∞ Φ) (hc : HasCompactSupport Φ)
    (hΦK : tsupport Φ ⊆ K) {A C : ℝ}
    (hA : ∀ j : ℕ, j ≤ 2 → ∀ p, ‖iteratedFDeriv ℝ j Φ p‖ ≤ A)
    (hC : ∀ j : ℕ, j ≤ 2 → ∀ X : Radial,
      ‖iteratedFDeriv ℝ j (axisBump : Radial → ℝ) X‖ ≤ C)
    {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    Integrable (pairing q b d (nearTest ε Φ)) volume ∧
      |∫ p, pairing q b d (nearTest ε Φ) p| ≤ nearConstant M A C r * ε ^ 2 := by
  let ψ := nearTest ε Φ
  have hψ : ContDiff ℝ ∞ ψ := nearTest_smooth hΦ ε
  have hA0 : 0 ≤ A := (norm_nonneg _).trans (hA 0 (by norm_num) 0)
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0 (by norm_num) 0)
  let X := 4 * (A * (C * ε⁻¹ ^ 2))
  have hX : 0 ≤ X := by dsimp [X]; positivity
  have hψb : ∀ j : ℕ, j ≤ 2 → ∀ p, ‖iteratedFDeriv ℝ j ψ p‖ ≤ X :=
    fun j hj p => nearTest_jet_le hΦ hA hC hε hε1 hj p
  have hsupp : tsupport ψ ⊆ K ∩ axisTube ε r := by
    intro p hp
    obtain ⟨hΦp, hRp⟩ := tsupport_nearTest hε Φ hp
    have hpK := hΦK hΦp
    have hpr := hKr p hpK
    refine ⟨hpK, ?_, ?_, ?_⟩
    · have ht : |p.1| ≤ r := by simpa only [Real.norm_eq_abs] using (norm_fst_le p).trans hpr
      exact abs_le.mp ht
    · simpa only [mem_closedBall, dist_zero_right, Set.mem_ofPred_eq] using hRp
    · have hz : |p.2.2| ≤ r := by
        simpa only [Real.norm_eq_abs] using (norm_snd_le p.2).trans ((norm_snd_le p).trans hpr)
      exact abs_le.mp hz
  have hQ : 0 ≤ M * (2 * M + 5) * X := by positivity
  have hmain := integral_abs_le_on_support (axisTube_compact ε r).measure_lt_top
    (g := pairing q b d ψ) (Q := M * (2 * M + 5) * X)
    (fun p hp => pairing_zero (fun h => hp (hsupp h).2) q b d)
    (fun p _ => by
      by_cases hp : p ∈ tsupport ψ
      · obtain ⟨hqp, hbp, hdp⟩ := hbd p (hsupp hp).1
        have hj := adjoint_abs_le (hψ.of_le (by simp)) p (b p) (d p)
        have hbr : |directional (1, 0) ψ p + fderiv ℝ ψ p (0, b p) + d p * ψ p +
            partialLaplacian (fun j => (0, radialDirection j)) ψ p| ≤ (2 * M + 5) * X := by
          refine hj.trans ?_
          calc
            _ ≤ (1 + M) * X + M * X + 4 * X := by
              gcongr
              · exact hψb 1 (by norm_num) p
              · exact hψb 0 (by norm_num) p
              · exact hψb 2 (by norm_num) p
            _ = _ := by ring
        rw [pairing_eq, abs_mul]
        exact (mul_le_mul hqp hbr (abs_nonneg _) hM).trans_eq (by ring)
      · rw [pairing_zero hp q b d, abs_zero]
        exact hQ)
  rw [volume_axisTube ε r hε.le hr] at hmain
  refine ⟨pairing_integrable hq hb hd hψ (nearTest_compact hc ε), hmain.trans_eq ?_⟩
  dsimp [X, nearConstant]
  field_simp [ne_of_gt hε]
  ring

/-- Uniformity in the actual index is explicit: one constant and one
finite discarded prefix work for EVERY sufficiently small cutoff. -/
theorem uniform_near_axis_bound {q d : ℕ → Point → ℝ} {b : ℕ → Point → LiftSpace}
    (hq : ∀ n, Continuous (q n)) (hb : ∀ n, Continuous (b n)) (hd : ∀ n, Continuous (d n))
    {K : Set Point} {r M : ℝ} (hr : 0 ≤ r) (hKr : ∀ p ∈ K, ‖p‖ ≤ r) (hM : 0 ≤ M)
    (hbd : ∀ᶠ n in atTop, ∀ p ∈ K, |q n p| ≤ M ∧ ‖b n p‖ ≤ M ∧ |d n p| ≤ M)
    {Φ : Point → ℝ} (hΦ : ContDiff ℝ ∞ Φ) (hc : HasCompactSupport Φ) (hΦK : tsupport Φ ⊆ K) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n in atTop, ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      Integrable (pairing (q n) (b n) (d n) (nearTest ε Φ)) volume ∧
        |∫ p, pairing (q n) (b n) (d n) (nearTest ε Φ) p| ≤ C * ε ^ 2 := by
  obtain ⟨A, hA0, hA⟩ := exists_jet_bound hΦ hc
  obtain ⟨D, hD0, hD⟩ := axisBump_jet_bound
  refine ⟨nearConstant M A D r, nearConstant_nonneg hM hA0 hD0 r, ?_⟩
  filter_upwards [hbd] with n hn ε hε hε1
  exact near_axis_pairing_abs_le hr hKr (hq n) (hb n) (hd n) hM hn hΦ hc hΦK hA hD hε hε1

end Mettapedia.FluidDynamics.NavierStokes.CIVAxisResidual
