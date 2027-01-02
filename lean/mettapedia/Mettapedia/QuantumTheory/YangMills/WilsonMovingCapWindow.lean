/-
Copyright (c) 2026 Oruzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Oruzi
-/
import Mettapedia.QuantumTheory.YangMills.SU2WilsonBlockIntegration
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Haar windows with moving centers

Right translation fixes the radial integration sets. A common translated
cost can then be used on both endpoints, with the full change of cost in the
integrand. The normalized comparison preserves the positive passed-cap mass.
-/

noncomputable section
set_option autoImplicit false

open MeasureTheory

namespace Mettapedia.QuantumTheory.YangMills.WilsonMovingCapWindow

open SU2WilsonBlockPilot (SU2)

variable {ι : Type*} [Fintype ι]

/-- A window mass in relative coordinates. The cost includes the fixed
exterior and any kernel normalizers. -/
def radialMass (w : ι → SU2) (A : Set (ι → SU2)) (H : (ι → SU2) → ℝ) : ℝ :=
  ∫ r in A, Real.exp (-H (r * w)) ∂volume

/-- Translating the full window around an actual center permits a common
core cost in relative coordinates, with its exact correction and insertion. -/
theorem physical_mass_eq_core_mul_correction (w core : ι → SU2)
    (A : Set (ι → SU2)) (H K : (ι → SU2) → ℝ) :
    (∫ u in {u | u * w⁻¹ ∈ A}, Real.exp (-(H u + K u)) ∂volume) =
      ∫ r in A, Real.exp (-H (r * core)) *
        Real.exp (-(H (r * w) - H (r * core) + K (r * w))) ∂volume := by
  have hp : MeasurePreserving (fun r : ι → SU2 => r * w) volume volume :=
    measurePreserving_pi (fun _ => (volume : Measure SU2)) (fun _ => volume)
      (fun i => measurePreserving_mul_right volume (w i))
  rw [← hp.setIntegral_preimage_emb (measurableEmbedding_mulRight w)]
  have hA : (fun r : ι → SU2 => r * w) ⁻¹' {u | u * w⁻¹ ∈ A} = A := by
    ext r
    simp [mul_assoc]
  rw [hA]
  apply integral_congr_ae
  filter_upwards with r
  rw [← Real.exp_add]
  congr 1
  ring

private theorem radialMass_le_of_cost (w core : ι → SU2)
    (A : Set (ι → SU2)) (H : C(ι → SU2, ℝ)) {B : ℝ}
    (hB : ∀ r, H (r * w) - H (r * core) ≤ B) :
    radialMass core A H ≤ Real.exp B * radialMass w A H := by
  classical
  let μ := (volume : Measure (ι → SU2)).restrict A
  have hc (v : ι → SU2) : Continuous (fun r => Real.exp (-H (r * v))) := by
    have hm : Continuous (fun r : ι → SU2 => r * v) :=
      continuous_id.fun_mul continuous_const
    exact (H.continuous.comp hm).neg.rexp
  have hi (v : ι → SU2) : Integrable (fun r => Real.exp (-H (r * v))) μ :=
    (hc v).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  change (∫ r, Real.exp (-H (r * core)) ∂μ) ≤
    Real.exp B * ∫ r, Real.exp (-H (r * w)) ∂μ
  rw [← integral_const_mul]
  apply integral_mono (hi core) ((hi w).const_mul _)
  intro r
  dsimp only
  rw [← Real.exp_add]
  exact Real.exp_le_exp.mpr (by linarith only [hB r])

/-- A cost oscillation bound transfers any failed-to-passed window mass
ratio with twice the logarithmic debit, including when the failed mass
vanishes. The core passed mass is positive under the same comparison. -/
theorem radialMass_ratio_le_of_cost (w core : ι → SU2)
    (fail good : Set (ι → SU2)) (H : C(ι → SU2, ℝ)) {B : ℝ}
    (hB : ∀ r, |H (r * w) - H (r * core)| ≤ B)
    (hgood : 0 < radialMass w good H) :
    0 < radialMass core good H ∧
      radialMass core fail H / radialMass core good H ≤
        Real.exp (2 * B) * (radialMass w fail H / radialMass w good H) := by
  have hf := radialMass_le_of_cost w core fail H (fun r => (abs_le.mp (hB r)).2)
  have hg := radialMass_le_of_cost core w good H (fun r => by
    linarith only [(abs_le.mp (hB r)).1])
  have hcore : 0 < radialMass core good H := by
    by_contra! h
    exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos (Real.exp_nonneg _) h)) (hgood.trans_le hg)
  have hn : 0 ≤ radialMass w fail H := integral_nonneg (fun _ => Real.exp_nonneg _)
  refine ⟨hcore, ?_⟩
  rw [← mul_div_assoc]
  apply (div_le_div_iff₀ hcore hgood).mpr
  calc
    radialMass core fail H * radialMass w good H ≤
        (Real.exp B * radialMass w fail H) * radialMass w good H :=
      mul_le_mul_of_nonneg_right hf hgood.le
    _ ≤ (Real.exp B * radialMass w fail H) * (Real.exp B * radialMass core good H) :=
      mul_le_mul_of_nonneg_left hg (mul_nonneg (Real.exp_nonneg _) hn)
    _ = (Real.exp (2 * B) * radialMass w fail H) * radialMass core good H := by
      rw [two_mul, Real.exp_add]
      ring

end Mettapedia.QuantumTheory.YangMills.WilsonMovingCapWindow
