/-
Copyright (c) 2026 Oruzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Oruzi
-/
import Mettapedia.QuantumTheory.YangMills.WilsonRegionalReserveDebit
import Mettapedia.QuantumTheory.YangMills.WilsonRetainedOccupation
import Mettapedia.QuantumTheory.YangMills.WilsonMatchedCollar
import Mettapedia.ProbabilityTheory.ExponentialTiltTransition

/-!
# Varying-trial cutoff prices for the second generated Wilson law

The trial field may vary with the retained field and fluctuating collar.
A comparison of the uncut denominators converts the selected Wilson
moment into a price for the original cutoff under the actual outgoing law.
Rooted displacements and retained curvatures also share a fractional
source bound under the exact winding-tilted joint law.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000

open Finset MeasureTheory
open scoped Classical Topology Quaternion

namespace Mettapedia.QuantumTheory.YangMills.WilsonVaryingTrialSource

open StrongCouplingCrossing (Site Plane Link Plaquette support)
open WilsonDyadicGeometry (doubleIndex)
open SU2WilsonAveragedBlock (Field coarseDensity coarseDensity_pos coarseLaw fineLaw
  coarseLaw_probability conditionalLaw integral_conditionalLaw project expectation_project)
open WilsonBlockElimination (expectation partition_pos integral_normalizedLaw marginal marginal_pos)
open WilsonPhysicalWindowCompensation (cellPlaquettes cellBad cellBad_bounds faceChord centerCurvature)
open WilsonRegionalReserveDebit (markedCurvature prod_cellBad_le_tilt)
open SU2WilsonAssembly.ScaleTwo (plaquetteAction plaquetteAction_apply)
open WilsonKineticWinding (integerEnergy integerEnergy_nonneg)
open WilsonKineticResponse (sourceRate)
open WilsonSecondGeneratedSources (secondEntropy secondWilsonRate integer_add_fractional_source)
open CompactTransferGap.IntegralKernel (integrable_continuous_fun)

private abbrev secondPrior (n : ℕ) (β : ℝ) : C(Field (doubleIndex n), ℝ) :=
  WilsonRetainedOccupation.secondPrior n β (4 * β) (4 * β)

private theorem secondPrior_pos (n : ℕ) (β : ℝ) (U : Field (doubleIndex n)) :
    0 < secondPrior n β U :=
  WilsonRetainedOccupation.secondPrior_pos n β (4 * β) (4 * β) U

private def windingWeight {n : ℕ} (j : ℕ) (β' t : ℝ) (T : Finset (Plaquette 4 n)) :
    C(Field n, ℝ) :=
  ⟨fun U => Real.exp (t * β' * integerEnergy j T U), by fun_prop⟩

/-- The actual second marginal with its explicit selected winding insertion. -/
def tiltedPrior (n j : ℕ) (β β' t : ℝ) (T : Finset (Plaquette 4 (doubleIndex n))) :
    C(Field (doubleIndex n), ℝ) :=
  secondPrior n β * windingWeight j β' t T

theorem tiltedPrior_pos (n j : ℕ) (β β' t : ℝ) (T : Finset (Plaquette 4 (doubleIndex n)))
    (U : Field (doubleIndex n)) : 0 < tiltedPrior n j β β' t T U :=
  mul_pos (secondPrior_pos n β U) (Real.exp_pos _)

section BoundarySources

open SU2WilsonAveragedBlock (jointLaw jointLaw_probability integral_joint_fine integral_joint_coarse)
open WilsonRetainedOccupation (thirdWilsonRate thirdEntropy third_fractional_source)
open WilsonRootNoiseBirth (noiseEnergy)

/-- Rooted-displacement source strength in the actual next joint law. -/
def boundaryNoiseRate : ℝ := WilsonRootNoiseBirth.sourceRate secondWilsonRate

theorem boundaryNoiseRate_pos : 0 < boundaryNoiseRate :=
  WilsonRootNoiseBirth.sourceRate_pos WilsonSecondGeneratedSources.secondWilsonRate_pos

def boundaryNoiseEntropy : ℝ := 264 * secondEntropy + 256 * boundaryNoiseRate

private theorem fractional_noise_source (n : ℕ) {β : ℝ} (hβ : 0 < β)
    (a : Link 4 (doubleIndex n) → ℝ) (ha : ∀ l, 0 ≤ a l) (ha₁ : ∀ l, a l ≤ 1) :
    (∫ x, Real.exp (boundaryNoiseRate * β * ∑ l, a l * noiseEnergy x.1 x.2 l)
      ∂jointLaw n (4 * β) (secondPrior n β)) ≤ Real.exp (boundaryNoiseEntropy * ∑ l, a l) := by
  let μ := jointLaw n (4 * β) (secondPrior n β)
  let _ := jointLaw_probability n (4 * β) (secondPrior n β) (secondPrior_pos n β)
  have h := Mettapedia.ProbabilityTheory.FiniteExponentialSources.fractional_source μ univ
    (fun l (x : Field n × Field (doubleIndex n)) => boundaryNoiseRate * β * noiseEnergy x.1 x.2 l)
    (fun _ => boundaryNoiseEntropy) a (by intro l; fun_prop) ha ha₁
    (fun S _ => integrable_continuous_fun μ (by fun_prop)) (fun S _ => by
      simp only [← mul_sum, sum_const, nsmul_eq_mul, mul_comm (S.card : ℝ)]
      apply WilsonRootNoiseBirth.current_noise_source_le n
        WilsonSecondGeneratedSources.secondWilsonRate_pos WilsonSecondGeneratedSources.secondEntropy_pos.le
        hβ le_rfl (secondPrior n β) (secondPrior_pos n β) _ S
      intro T
      simpa only [← plaquetteAction_apply, fineLaw, coarseLaw, secondPrior,
        WilsonRetainedOccupation.secondPrior] using
        WilsonSecondGeneratedSources.wilson_source (doubleIndex n) hβ le_rfl le_rfl T)
  have he (x : Field n × Field (doubleIndex n)) :
      (∑ l, a l * (boundaryNoiseRate * β * noiseEnergy x.1 x.2 l)) =
        boundaryNoiseRate * β * ∑ l, a l * noiseEnergy x.1 x.2 l := by
    rw [mul_sum]
    exact sum_congr rfl fun l _ => by ring
  simpa only [μ, he, ← sum_mul, mul_comm (∑ l, a l) boundaryNoiseEntropy] using h.2

private theorem integral_winding_tilt_joint (n j : ℕ) (β β' t : ℝ)
    (T : Finset (Plaquette 4 (doubleIndex n))) (F : C(Field n × Field (doubleIndex n), ℝ)) :
    (∫ x, F x ∂jointLaw n (4 * β) (tiltedPrior n j β β' t T)) =
      (∫ x, windingWeight j β' t T x.2 * F x ∂jointLaw n (4 * β) (secondPrior n β)) /
        (∫ x, windingWeight j β' t T x.2 ∂jointLaw n (4 * β) (secondPrior n β)) := by
  let W := WilsonKernelTransport.joint volume (SU2WilsonAveragedBlock.kernel n (4 * β))
    (secondPrior n β)
  let Z := WilsonKernelTransport.joint volume (SU2WilsonAveragedBlock.kernel n (4 * β))
    (tiltedPrior n j β β' t T)
  let A : C(Field n × Field (doubleIndex n), ℝ) :=
    WilsonKernelTransport.fineMark (windingWeight j β' t T)
  let ν : Measure (Field n × Field (doubleIndex n)) := volume.prod volume
  have hW := WilsonKernelTransport.joint_pos volume (SU2WilsonAveragedBlock.kernel n (4 * β))
    (secondPrior n β) (secondPrior_pos n β)
  have hZ := WilsonKernelTransport.joint_pos volume (SU2WilsonAveragedBlock.kernel n (4 * β))
    (tiltedPrior n j β β' t T) (tiltedPrior_pos n j β β' t T)
  have he : Z = W * A := by
    ext x
    change (secondPrior n β x.2 * windingWeight j β' t T x.2) *
        (SU2WilsonAveragedBlock.kernel n (4 * β)).density x =
      (secondPrior n β x.2 * (SU2WilsonAveragedBlock.kernel n (4 * β)).density x) *
        windingWeight j β' t T x.2
    ring
  change (∫ x, F x ∂WilsonBlockElimination.normalizedLaw ν Z) =
    (∫ x, (A * F) x ∂WilsonBlockElimination.normalizedLaw ν W) /
      (∫ x, A x ∂WilsonBlockElimination.normalizedLaw ν W)
  rw [integral_normalizedLaw ν Z hZ F, integral_normalizedLaw ν W hW (A * F),
    integral_normalizedLaw ν W hW A, he]
  simp only [expectation, ContinuousMap.mul_apply, mul_assoc]
  rw [div_div_div_cancel_right₀ (partition_pos ν W hW).ne']

/-- Rooted displacements and retained curvatures share a fractional source
budget in the actual winding-tilted two-incoming, one-outgoing Wilson law.
The original current winding insertion stays in the joint normalizer. -/
theorem joint_fractional_boundary_source (n j : ℕ) {β β' t : ℝ}
    (hβ : 0 < β) (hβ' : 0 ≤ β') (hβ'β : β' ≤ β) (ht : 0 ≤ t) (htσ : t ≤ sourceRate)
    (T : Finset (Plaquette 4 (doubleIndex n)))
    (a : Link 4 (doubleIndex n) → ℝ) (b : Plaquette 4 n → ℝ)
    (ha : ∀ l, 0 ≤ a l) (ha₁ : ∀ l, a l ≤ 1) (hb : ∀ q, 0 ≤ b q) (hb₁ : ∀ q, b q ≤ 1) :
    (∫ x, Real.exp ((boundaryNoiseRate * β / 3) * ∑ l, a l * noiseEnergy x.1 x.2 l +
        (thirdWilsonRate * β / 3) * ∑ q, b q * plaquetteAction q x.1)
      ∂jointLaw n (4 * β) (tiltedPrior n j β β' t T)) ≤
      Real.exp ((boundaryNoiseEntropy * ∑ l, a l) / 3 +
        (thirdEntropy * ∑ q, b q) / 3 + secondEntropy * T.card / 3) := by
  let X := Field n × Field (doubleIndex n)
  let μ := jointLaw n (4 * β) (secondPrior n β)
  let _ := jointLaw_probability n (4 * β) (secondPrior n β) (secondPrior_pos n β)
  let A (x : X) := boundaryNoiseRate * β * ∑ l, a l * noiseEnergy x.1 x.2 l
  let B (x : X) := thirdWilsonRate * β * ∑ q, b q * plaquetteAction q x.1
  let Q (x : X) := t * β' * integerEnergy j T x.2
  let F : Fin 3 → X → ℝ := ![A, B, fun x => 3 * Q x]
  let C : Fin 3 → ℝ := ![boundaryNoiseEntropy * ∑ l, a l,
    thirdEntropy * ∑ q, b q, secondEntropy * T.card]
  have hA : Continuous A := by dsimp [A, X]; fun_prop
  have hB : Continuous B := by dsimp [B, X]; fun_prop
  have hQ : Continuous Q := by dsimp [Q, X]; fun_prop
  have hF (i : Fin 3) : Continuous (F i) := by
    fin_cases i
    · exact hA
    · exact hB
    · exact hQ.const_mul 3
  have hsrc (i : Fin 3) : (∫ x, Real.exp (F i x) ∂μ) ≤ Real.exp (C i) := by
    fin_cases i
    · exact fractional_noise_source n hβ a ha ha₁
    · change (∫ x, Real.exp (B x) ∂μ) ≤ Real.exp (thirdEntropy * ∑ q, b q)
      let mark : C(Field n, ℝ) := ⟨fun V =>
        Real.exp (thirdWilsonRate * β * ∑ q, b q * plaquetteAction q V), by fun_prop⟩
      change (∫ x, mark x.1 ∂μ) ≤ _
      rw [integral_joint_coarse n (4 * β) (secondPrior n β) (secondPrior_pos n β) mark]
      exact third_fractional_source n hβ le_rfl le_rfl le_rfl b hb hb₁
    · change (∫ x, Real.exp (3 * Q x) ∂μ) ≤ Real.exp (secondEntropy * T.card)
      let mark : C(Field (doubleIndex n), ℝ) := ⟨fun U =>
        Real.exp ((4 * sourceRate) * β * integerEnergy j T U), by fun_prop⟩
      have hpoint (x : X) : Real.exp (3 * Q x) ≤ mark x.2 := by
        apply Real.exp_le_exp.mpr
        have htβ := mul_le_mul htσ hβ'β hβ' (by linarith : 0 ≤ sourceRate)
        have hc : 3 * (t * β') ≤ (4 * sourceRate) * β := by
          nlinarith only [htβ, mul_nonneg (ht.trans htσ) hβ.le]
        simpa only [Q, mark, ContinuousMap.coe_mk, ← mul_assoc] using
          mul_le_mul_of_nonneg_right hc (integerEnergy_nonneg j T x.2)
      refine (integral_mono (integrable_continuous_fun μ (hQ.const_mul 3).rexp)
        (integrable_continuous_fun μ (mark.continuous.comp continuous_snd)) hpoint).trans ?_
      change (∫ x, mark x.2 ∂jointLaw n (4 * β) (secondPrior n β)) ≤ _
      rw [integral_joint_fine n (4 * β) (secondPrior n β) (secondPrior_pos n β) mark]
      exact WilsonSecondGeneratedSources.integer_source (doubleIndex n) j hβ le_rfl le_rfl T
  have hmix := Mettapedia.ProbabilityTheory.ExponentialTiltTransition.integral_exp_convexCombination_le
    μ univ (fun _ : Fin 3 => (1 / 3 : ℝ)) C F (by norm_num) (by norm_num)
    (fun i _ => (hF i).measurable.aemeasurable)
    (fun i _ => integrable_continuous_fun μ (hF i).rexp) (fun i _ => hsrc i)
  let M : C(X, ℝ) := ⟨fun x => Real.exp (A x / 3 + B x / 3), (hA.div_const 3 |>.add
    (hB.div_const 3)).rexp⟩
  have hsum (x : X) : (∑ i : Fin 3, (1 / 3 : ℝ) * F i x) = Q x + (A x / 3 + B x / 3) := by
    rw [Fin.sum_univ_three]
    change (1 / 3) * A x + (1 / 3) * B x + (1 / 3) * (3 * Q x) = _
    ring
  simp_rw [hsum, Real.exp_add (Q _)] at hmix
  have hbudget : (∑ i : Fin 3, (1 / 3 : ℝ) * C i) =
      (boundaryNoiseEntropy * ∑ l, a l) / 3 + (thirdEntropy * ∑ q, b q) / 3 +
        secondEntropy * T.card / 3 := by
    rw [Fin.sum_univ_three]
    change (1 / 3) * (boundaryNoiseEntropy * ∑ l, a l) +
      (1 / 3) * (thirdEntropy * ∑ q, b q) + (1 / 3) * (secondEntropy * T.card) = _
    ring
  rw [hbudget] at hmix
  have hden : 1 ≤ ∫ x, windingWeight j β' t T x.2 ∂μ := by
    change 1 ≤ ∫ x : X, Real.exp (Q x) ∂μ
    simpa only [integral_const, probReal_univ, smul_eq_mul, one_mul] using
      integral_mono (integrable_const (1 : ℝ) : Integrable (fun _ : X => (1 : ℝ)) μ)
        (integrable_continuous_fun μ hQ.rexp) (fun x =>
          Real.one_le_exp (by dsimp [Q]; positivity [integerEnergy_nonneg j T x.2]))
  have hnum : 0 ≤ ∫ x : X, windingWeight j β' t T x.2 * M x ∂μ :=
    integral_nonneg (fun _ => mul_nonneg (Real.exp_nonneg _) (Real.exp_nonneg _))
  have hexact := integral_winding_tilt_joint n j β β' t T M
  have hbound := hexact.trans_le ((div_le_self hnum hden).trans hmix)
  convert hbound using 2
  funext x
  change Real.exp _ = Real.exp (A x / 3 + B x / 3)
  congr 1
  dsimp only [A, B]
  ring

end BoundarySources

private def physicalSourceWeight (n : ℕ) (β : ℝ)
    (z : Plaquette 4 (doubleIndex n) → ℝ) : C(Field (doubleIndex n), ℝ) :=
  ⟨fun U => Real.exp ((secondWilsonRate / 2) * β * ∑ p, z p * plaquetteAction p U),
    by fun_prop⟩

/-- The literal second Wilson prior with its winding and fractional physical sources. -/
def sourcedPrior (n j : ℕ) (β β' t : ℝ) (T : Finset (Plaquette 4 (doubleIndex n)))
    (z : Plaquette 4 (doubleIndex n) → ℝ) : C(Field (doubleIndex n), ℝ) :=
  tiltedPrior n j β β' t T * physicalSourceWeight n β z

theorem sourcedPrior_pos (n j : ℕ) (β β' t : ℝ) (T : Finset (Plaquette 4 (doubleIndex n)))
    (z : Plaquette 4 (doubleIndex n) → ℝ) (U : Field (doubleIndex n)) :
    0 < sourcedPrior n j β β' t T z U :=
  mul_pos (tiltedPrior_pos n j β β' t T U) (Real.exp_pos _)

/-- The normalized outgoing density of a modified prior relative to the
original third Wilson marginal. Both normalizers are fine partition functions. -/
def outgoingRelativeDensity (n : ℕ) (β : ℝ) (W : C(Field (doubleIndex n), ℝ)) :
    C(Field n, ℝ) :=
  ⟨fun V => (coarseDensity n (4 * β) W V / ∫ U, W U) /
      (coarseDensity n (4 * β) (secondPrior n β) V / ∫ U, secondPrior n β U),
    (by fun_prop : Continuous (fun V => coarseDensity n (4 * β) W V / ∫ U, W U)).div
      (by fun_prop) (fun V => div_ne_zero
        (coarseDensity_pos n (4 * β) _ (secondPrior_pos n β) V).ne'
        (partition_pos volume _ (secondPrior_pos n β)).ne')⟩

theorem outgoingRelativeDensity_pos (n : ℕ) (β : ℝ) (W : C(Field (doubleIndex n), ℝ))
    (hW : ∀ U, 0 < W U) (V : Field n) : 0 < outgoingRelativeDensity n β W V :=
  div_pos (div_pos (coarseDensity_pos _ _ _ hW V) (partition_pos volume W hW))
    (div_pos (coarseDensity_pos _ _ _ (secondPrior_pos n β) V)
      (partition_pos volume _ (secondPrior_pos n β)))

theorem outgoingLaw_eq_withDensity (n : ℕ) (β : ℝ) (W : C(Field (doubleIndex n), ℝ))
    (hW : ∀ U, 0 < W U) :
    coarseLaw n (4 * β) W =
      (coarseLaw n (4 * β) (secondPrior n β)).withDensity
        (fun V => ENNReal.ofReal (outgoingRelativeDensity n β W V)) := by
  unfold coarseLaw WilsonBlockElimination.normalizedLaw
  rw [SU2WilsonAveragedBlock.partition_coarse n (4 * β) W,
    SU2WilsonAveragedBlock.partition_coarse n (4 * β) (secondPrior n β)]
  rw [← withDensity_mul volume (by fun_prop) (by fun_prop)]
  congr 1
  funext V
  rw [Pi.mul_apply, ← ENNReal.ofReal_mul
    (div_nonneg (coarseDensity_pos _ _ _ (secondPrior_pos n β) V).le
      (partition_pos volume _ (secondPrior_pos n β)).le)]
  dsimp only [outgoingRelativeDensity, ContinuousMap.coe_mk]
  congr 1
  field_simp [(partition_pos volume W hW).ne',
    (partition_pos volume _ (secondPrior_pos n β)).ne',
    (coarseDensity_pos _ _ _ (secondPrior_pos n β) V).ne']

/-- Under the fully modified law, dividing a mark by the exact outgoing
density ratio recovers its integral under the original outgoing law. -/
theorem integral_div_outgoingRelativeDensity (n : ℕ) (β : ℝ)
    (W : C(Field (doubleIndex n), ℝ)) (hW : ∀ U, 0 < W U) (F : Field n → ℝ) :
    (∫ V, F V / outgoingRelativeDensity n β W V ∂coarseLaw n (4 * β) W) =
      ∫ V, F V ∂coarseLaw n (4 * β) (secondPrior n β) := by
  rw [outgoingLaw_eq_withDensity n β W hW,
    integral_withDensity_eq_integral_toReal_smul (by fun_prop)
      (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun V => by
    change (ENNReal.ofReal (outgoingRelativeDensity n β W V)).toReal •
      (F V / outgoingRelativeDensity n β W V) = F V
    rw [ENNReal.toReal_ofReal (outgoingRelativeDensity_pos n β W hW V).le, smul_eq_mul]
    field_simp [(outgoingRelativeDensity_pos n β W hW V).ne']

/-- The marked expectation in the modified fine law includes the exact
relative density when averaged against the original outgoing law. -/
theorem integral_fineLaw_eq_outgoing_weighted (n : ℕ) (β : ℝ)
    (W : C(Field (doubleIndex n), ℝ)) (hW : ∀ U, 0 < W U) (B : C(Field (doubleIndex n), ℝ)) :
    (∫ U, B U ∂fineLaw n W) =
      ∫ V, outgoingRelativeDensity n β W V * project n (4 * β) W hW B V
        ∂coarseLaw n (4 * β) (secondPrior n β) := by
  have h := integral_div_outgoingRelativeDensity n β W hW
    (fun V => outgoingRelativeDensity n β W V * project n (4 * β) W hW B V)
  have hcancel (V : Field n) :
      (outgoingRelativeDensity n β W V * project n (4 * β) W hW B V) /
        outgoingRelativeDensity n β W V = project n (4 * β) W hW B V := by
    field_simp [(outgoingRelativeDensity_pos n β W hW V).ne']
  simp_rw [hcancel] at h
  rw [← h]
  unfold fineLaw coarseLaw
  rw [integral_normalizedLaw volume _ hW,
    integral_normalizedLaw volume _ (coarseDensity_pos n (4 * β) W hW)]
  exact (expectation_project n (4 * β) W hW B).symm

/-- A localized exponential bound on the actual sourced reverse mark
integrates against the original outgoing law with the same per-face rate cap. -/
theorem averaged_sourced_projection_le (n j : ℕ) {β β' t k : ℝ}
    (hβ : 0 < β) (T : Finset (Plaquette 4 (doubleIndex n)))
    (z : Plaquette 4 (doubleIndex n) → ℝ) (B : C(Field (doubleIndex n), ℝ))
    (w : Plaquette 4 n → ℝ) (hw : ∀ q, 0 ≤ w q)
    (hcap : ∀ q, w q ≤ WilsonRetainedOccupation.thirdWilsonRate) :
    let W := sourcedPrior n j β β' t T z
    let P := project n (4 * β) W (sourcedPrior_pos n j β β' t T z) B
    (∀ V, P V ≤ Real.exp (k + β * ∑ q, w q * plaquetteAction q V)) →
      (∫ V, P V ∂coarseLaw n (4 * β) (secondPrior n β)) ≤ Real.exp
        (k + WilsonRetainedOccupation.thirdEntropy *
          ∑ q, w q / WilsonRetainedOccupation.thirdWilsonRate) := by
  intro W P hP
  let u := WilsonRetainedOccupation.thirdWilsonRate
  have hu : 0 < u := WilsonRetainedOccupation.thirdWilsonRate_pos
  let ν := coarseLaw n (4 * β) (secondPrior n β)
  let _ : IsProbabilityMeasure ν := coarseLaw_probability n (4 * β) _ (secondPrior_pos n β)
  let a : Plaquette 4 n → ℝ := fun q => w q / u
  let E (V : Field n) := u * β * ∑ q, a q * plaquetteAction q V
  have hE (V : Field n) : β * ∑ q, w q * plaquetteAction q V = E V := by
    have hsum : u * ∑ q, a q * plaquetteAction q V = ∑ q, w q * plaquetteAction q V := by
      rw [mul_sum]
      apply Finset.sum_congr rfl
      intro q _
      change u * ((w q / u) * plaquetteAction q V) = w q * plaquetteAction q V
      rw [← mul_assoc, mul_comm u (w q / u), div_mul_cancel₀ _ hu.ne']
    rw [← hsum]
    dsimp only [E]
    ring
  have hmoment := WilsonRetainedOccupation.third_fractional_source n hβ le_rfl le_rfl le_rfl a
    (fun q => div_nonneg (hw q) hu.le) (fun q => (div_le_one hu).mpr (hcap q))
  calc
    (∫ V, P V ∂ν) ≤ ∫ V, Real.exp k * Real.exp (E V) ∂ν := by
      apply integral_mono (integrable_continuous_fun ν P.continuous)
        (integrable_continuous_fun ν (by dsimp [E]; fun_prop))
      intro V
      change P V ≤ Real.exp k * Real.exp (E V)
      rw [← Real.exp_add, ← hE V]
      exact hP V
    _ ≤ _ := by
      rw [integral_const_mul, Real.exp_add]
      exact mul_le_mul_of_nonneg_left hmoment (Real.exp_nonneg _)

/-- A guard can be inserted without renormalizing it. The source remains in
the reverse conditional law while the original third marginal pays the
local retained-curvature debit. -/
theorem guarded_sourced_projection_le (n j : ℕ) {β β' t k a : ℝ}
    (hβ : 0 < β) (T : Finset (Plaquette 4 (doubleIndex n)))
    (z : Plaquette 4 (doubleIndex n) → ℝ) (B : C(Field (doubleIndex n), ℝ))
    (hB : ∀ U, |B U| ≤ 1) (guard : Set (Field n)) (hguard : MeasurableSet guard)
    (w : Plaquette 4 n → ℝ) (ha : a ∈ Set.Icc (0 : ℝ) 1)
    (hw : ∀ q, 0 ≤ w q) (hcap : ∀ q, a * w q ≤ WilsonRetainedOccupation.thirdWilsonRate) :
    let W := sourcedPrior n j β β' t T z
    let P := project n (4 * β) W (sourcedPrior_pos n j β β' t T z) B
    (∀ V ∈ guard, P V ≤ Real.exp (k + β * ∑ q, w q * plaquetteAction q V)) →
      (∫ V in guard, P V ∂coarseLaw n (4 * β) (secondPrior n β)) ≤ Real.exp
        (a * k + WilsonRetainedOccupation.thirdEntropy *
          ∑ q, a * w q / WilsonRetainedOccupation.thirdWilsonRate) := by
  intro W P hP
  let ν := coarseLaw n (4 * β) (secondPrior n β)
  let _ : IsProbabilityMeasure ν := coarseLaw_probability n (4 * β) _ (secondPrior_pos n β)
  let F : Field n → ℝ := guard.indicator P
  have hF : Integrable F ν :=
    (integrable_continuous_fun ν P.continuous).indicator hguard
  have hF1 (V : Field n) : F V ≤ 1 := by
    change guard.indicator P V ≤ 1
    by_cases hV : V ∈ guard
    · rw [Set.indicator_of_mem hV]
      exact (le_abs_self _).trans (WilsonKernelTransport.abs_project_le volume volume
        (SU2WilsonAveragedBlock.kernel n (4 * β)) W
        (sourcedPrior_pos n j β β' t T z) B hB V)
    · rw [Set.indicator_of_notMem hV]
      exact zero_le_one
  have hFexp (V : Field n) : F V ≤ Real.exp (k + β * ∑ q, w q * plaquetteAction q V) := by
    change guard.indicator P V ≤ _
    by_cases hV : V ∈ guard
    · rw [Set.indicator_of_mem hV]
      exact hP V hV
    · rw [Set.indicator_of_notMem hV]
      exact Real.exp_nonneg _
  rw [← integral_indicator hguard]
  exact WilsonRetainedOccupation.thirdLaw_integral_le_of_local_debit n hβ le_rfl le_rfl le_rfl
    F w ha hw hcap hF hF1 hFexp

/-- Links on the six plaquettes of the marked cells, with shared links counted once. -/
def markedLinks {n : ℕ} (M : Finset (Site 4 (doubleIndex n))) : Finset (Link 4 (doubleIndex n)) :=
  (M ×ˢ (univ : Finset (Plane 4))).biUnion support

theorem card_markedLinks_le {n : ℕ} (M : Finset (Site 4 (doubleIndex n))) :
    (markedLinks M).card ≤ 24 * M.card := by
  have h := WilsonAveragedSmallLarge.card_supportUnion_le
    (M ×ˢ (univ : Finset (Plane 4)))
  simp only [card_product, card_univ, show Fintype.card (Plane 4) = 6 by decide] at h
  calc
    (markedLinks M).card ≤ 4 * (M.card * 6) := h
    _ = 24 * M.card := by ring

/-- Reset the marked links to the aligned lift in the cell-rooted gauge.
All other rooted coordinates retain their input values. -/
def resetMarkedLinks {n : ℕ} (M : Finset (Site 4 (doubleIndex n))) :
    C(Field n × Field (doubleIndex n), Field (doubleIndex n)) :=
  ⟨fun p l => if l ∈ markedLinks M then WilsonBlockGauge.referenceLift p.1 l
    else WilsonBlockGauge.gaugeFix p.2 l, by
    apply continuous_pi
    intro l
    split_ifs
    · unfold WilsonBlockGauge.referenceLift
      split_ifs <;> fun_prop
    · exact (continuous_apply l).comp (WilsonBlockGauge.continuous_gaugeFix.comp continuous_snd)⟩

/-- The whole reference partition with a trial that may vary over the
integration variables. The outgoing kernel and winding insertion are
evaluated at the integrated field. -/
def matchedWeight (n j : ℕ) (β β' t : ℝ) (T : Finset (Plaquette 4 (doubleIndex n)))
    (trial : C(Field n × Field (doubleIndex n), Field (doubleIndex n))) :
    C(Field n × Field (doubleIndex n), ℝ) :=
  ⟨fun p => secondPrior n β (trial p) *
    Real.exp (β' * (integerEnergy 1 univ (trial p) - integerEnergy 1 univ p.2)) *
    windingWeight j β' t T p.2 * SU2WilsonAveragedBlock.density n (4 * β) p, by fun_prop⟩

theorem matchedWeight_pos (n j : ℕ) (β β' t : ℝ) (T : Finset (Plaquette 4 (doubleIndex n)))
    (trial : C(Field n × Field (doubleIndex n), Field (doubleIndex n)))
    (p : Field n × Field (doubleIndex n)) : 0 < matchedWeight n j β β' t T trial p :=
  mul_pos (mul_pos (mul_pos (secondPrior_pos n β (trial p)) (Real.exp_pos _))
    (Real.exp_pos _)) (SU2WilsonAveragedBlock.density_pos _ _ _)

/-- The product of the original physical bad factors. -/
def physicalCutoff {n : ℕ} (θ : ℝ) (M : Finset (Site 4 (doubleIndex n))) :
    C(Field (doubleIndex n), ℝ) :=
  ⟨fun U => ∏ x ∈ M, cellBad θ x U, by
    apply continuous_finsetProd
    intro x _
    unfold cellBad
    fun_prop⟩

private theorem physicalCutoff_nonneg {n : ℕ} (θ : ℝ) (M : Finset (Site 4 (doubleIndex n)))
    (U : Field (doubleIndex n)) : 0 ≤ physicalCutoff θ M U :=
  prod_nonneg (fun x _ => (cellBad_bounds θ x U).1)

private theorem markedCurvature_eq {n : ℕ} (M : Finset (Site 4 (doubleIndex n)))
    (U : Field (doubleIndex n)) :
    markedCurvature M U = 2 * ∑ p ∈ M ×ˢ (univ : Finset (Plane 4)), plaquetteAction p U := by
  rw [markedCurvature, sum_product, mul_sum]
  apply sum_congr rfl
  intro x _
  have hcell : cellPlaquettes x = ({x} : Finset (Site 4 (doubleIndex n))) ×ˢ univ := by
    ext p
    simp only [cellPlaquettes, mem_filter, mem_univ, true_and, mem_product, mem_singleton, and_true]
  rw [centerCurvature, hcell, sum_product, sum_singleton, mul_sum]
  apply sum_congr rfl
  intro q _
  rw [faceChord, SU2WilsonCoordinates.norm_quaternion_sub_one_sq, plaquetteAction_apply]

/-- A retained curvature cost supplied by the reverse moment is carried by
the mark itself. Its integral uses the fully modified joint law. -/
theorem compensated_joint_cutoff_le (n : ℕ) {β θ v k : ℝ}
    (hβ : 0 ≤ β) (hθ : 0 < θ) (hv : 0 ≤ v)
    (W : C(Field (doubleIndex n), ℝ)) (hW : ∀ U, 0 < W U)
    (M : Finset (Site 4 (doubleIndex n))) (D : C(Field n, ℝ))
    (hD : ∀ V, (∫ U, Real.exp (v * β * markedCurvature M U)
        ∂conditionalLaw n (4 * β) W V) ≤ Real.exp (k + D V)) :
    (∫ p, Real.exp (- D p.1) * physicalCutoff θ M p.2
      ∂SU2WilsonAveragedBlock.jointLaw n (4 * β) W) ≤
        Real.exp (k - v * β * (θ / 2) ^ 2 * M.card) := by
  let Z := WilsonKernelTransport.joint volume (SU2WilsonAveragedBlock.kernel n (4 * β)) W
  have hZ := WilsonKernelTransport.joint_pos volume (SU2WilsonAveragedBlock.kernel n (4 * β)) W hW
  let F : C(Field n × Field (doubleIndex n), ℝ) :=
    WilsonKernelTransport.fineMark (physicalCutoff θ M)
  let C : C(Field n, ℝ) := ⟨fun V => Real.exp (- D V), by fun_prop⟩
  let C' := WilsonBlockElimination.lift (I := Field (doubleIndex n)) C
  let P := project n (4 * β) W hW (physicalCutoff θ M)
  let ν := coarseLaw n (4 * β) W
  let _ : IsProbabilityMeasure ν := coarseLaw_probability n (4 * β) W hW
  have hfac : WilsonBlockElimination.project volume Z hZ (F * C') = P * C := by
    ext V
    change (marginal volume (Z * (F * C'))) V / (marginal volume Z) V =
      ((marginal volume (Z * F)) V / (marginal volume Z) V) * C V
    rw [← mul_assoc, WilsonBlockElimination.marginal_mul_lift, ContinuousMap.mul_apply,
      mul_div_right_comm]
  have htransport : (∫ p, Real.exp (- D p.1) * physicalCutoff θ M p.2
      ∂SU2WilsonAveragedBlock.jointLaw n (4 * β) W) = ∫ V, (P * C) V ∂ν := by
    have h := WilsonBlockElimination.expectation_project volume volume Z hZ (F * C')
    rw [hfac] at h
    change (∫ p, C' p * F p ∂WilsonBlockElimination.normalizedLaw (volume.prod volume) Z) =
      ∫ V, (P * C) V ∂WilsonBlockElimination.normalizedLaw volume (marginal volume Z)
    calc
      _ = ∫ p, (F * C') p ∂WilsonBlockElimination.normalizedLaw (volume.prod volume) Z := by
        apply integral_congr_ae
        exact Filter.Eventually.of_forall fun p => mul_comm (C' p) (F p)
      _ = _ := by
        rw [integral_normalizedLaw _ Z hZ (F * C'),
          integral_normalizedLaw _ _ (marginal_pos _ _ hZ) (P * C)]
        exact h.symm
  rw [htransport]
  refine (integral_mono (integrable_continuous_fun ν (P * C).continuous)
    (integrable_const (Real.exp (k - v * β * (θ / 2) ^ 2 * M.card)))
    (fun V => ?_)).trans_eq (by simp)
  let l := v * β * (θ / 2) ^ 2 * M.card
  have hcont : Continuous (fun U : Field (doubleIndex n) => Real.exp (v * β * markedCurvature M U)) := by
    simp_rw [markedCurvature_eq]
    fun_prop
  have hP : P V ≤ Real.exp (-l) * ∫ U, Real.exp (v * β * markedCurvature M U)
        ∂conditionalLaw n (4 * β) W V := by
    let _ : IsProbabilityMeasure (conditionalLaw n (4 * β) W V) :=
      WilsonBlockElimination.isProbabilityMeasure_normalizedLaw volume (Z.curry V)
        (fun U => hZ (V,U))
    change project n (4 * β) W hW (physicalCutoff θ M) V ≤ _
    rw [← integral_conditionalLaw n (4 * β) W hW (physicalCutoff θ M), ← integral_const_mul]
    apply integral_mono (integrable_continuous_fun _ (physicalCutoff θ M).continuous)
      ((integrable_continuous_fun _ hcont).const_mul _)
    intro U
    change physicalCutoff θ M U ≤ Real.exp (-l) * Real.exp (v * β * markedCurvature M U)
    rw [← Real.exp_add]
    exact prod_cellBad_le_tilt hθ (mul_nonneg hv hβ) M U
  change P V * Real.exp (-D V) ≤ Real.exp (k - l)
  calc
    _ ≤ (Real.exp (-l) * Real.exp (k + D V)) * Real.exp (-D V) :=
      mul_le_mul_of_nonneg_right
        (hP.trans (mul_le_mul_of_nonneg_left (hD V) (Real.exp_nonneg _))) (Real.exp_nonneg _)
    _ = _ := by rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring

attribute [local irreducible] WilsonKineticResponse.sourceRate in
/-- The fractional source budget pays both the prior physical source and
the exponential envelope of a mark in the normalized second law. -/
theorem fine_source_envelope_le (n j : ℕ) {β β' t a : ℝ}
    (hβ : 0 < β) (hβ' : 0 ≤ β') (hβle : β' ≤ β) (ht : 0 ≤ t) (htmax : t ≤ sourceRate)
    (T : Finset (Plaquette 4 (doubleIndex n))) (z w : Plaquette 4 (doubleIndex n) → ℝ)
    (hz : ∀ p, 0 ≤ z p) (hw0 : ∀ p, 0 ≤ w p) (hw1 : ∀ p, w p ≤ 1)
    (B : C(Field (doubleIndex n), ℝ)) (hB0 : ∀ U, 0 ≤ B U)
    (hB : ∀ U, B U ≤ Real.exp
      (a + (secondWilsonRate / 2) * β * ∑ p, (w p - z p) * plaquetteAction p U)) :
    (∫ U, B U ∂fineLaw n (sourcedPrior n j β β' t T z)) ≤
      Real.exp (a + (secondEntropy / 2) * ((T.card : ℝ) + ∑ p, w p)) := by
  let W := secondPrior n β
  let G := windingWeight j β' t T * physicalSourceWeight n β z
  have hWG : W * G = sourcedPrior n j β β' t T z := by
    rw [sourcedPrior, tiltedPrior, mul_assoc]
  have hG (U : Field (doubleIndex n)) : 1 ≤ G U := by
    change 1 ≤ windingWeight j β' t T U * physicalSourceWeight n β z U
    apply one_le_mul_of_one_le_of_one_le
    · exact Real.one_le_exp (mul_nonneg (mul_nonneg ht hβ') (integerEnergy_nonneg j T U))
    · apply Real.one_le_exp
      apply mul_nonneg (mul_nonneg (div_nonneg WilsonSecondGeneratedSources.secondWilsonRate_pos.le
        (by norm_num)) hβ.le)
      exact sum_nonneg (fun p _ => mul_nonneg (hz p) (by
        rw [plaquetteAction_apply]
        exact (SU2WilsonBlockIntegration.potential_bounds _).1))
  let F : C(Field (doubleIndex n), ℝ) := ⟨fun U => Real.exp ((2 * sourceRate) * β *
    integerEnergy j T U + (secondWilsonRate / 2) * β * ∑ p, w p * plaquetteAction p U),
      by fun_prop⟩
  let μ := fineLaw n W
  let _ : IsProbabilityMeasure μ := WilsonBlockElimination.isProbabilityMeasure_normalizedLaw
    volume W (secondPrior_pos n β)
  have hmoment : (∫ U, F U ∂μ) ≤ _ :=
    integer_add_fractional_source (doubleIndex n) j hβ
      (s := 4 * β) (u := 4 * β) le_rfl le_rfl T w hw0 hw1
  have hpoint (U : Field (doubleIndex n)) : G U * B U ≤ Real.exp a * F U := by
    have htβ : t * β' ≤ (2 * sourceRate) * β := by
      have h := mul_le_mul htmax hβle hβ' (ht.trans htmax)
      linarith only [h, mul_nonneg (ht.trans htmax) hβ.le]
    have hsum : (∑ p, z p * plaquetteAction p U) +
        (∑ p, (w p - z p) * plaquetteAction p U) = ∑ p, w p * plaquetteAction p U := by
      rw [← sum_add_distrib]
      apply sum_congr rfl
      intro p _
      ring
    refine (mul_le_mul_of_nonneg_left (hB U) (zero_le_one.trans (hG U))).trans ?_
    simp only [G, windingWeight, physicalSourceWeight, F,
      ContinuousMap.mul_apply, ContinuousMap.coe_mk, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have he := mul_le_mul_of_nonneg_right htβ (integerEnergy_nonneg j T U)
    have hscaled := congrArg (fun x : ℝ => (secondWilsonRate / 2) * β * x) hsum
    nlinarith only [he, hscaled]
  have hZ : (∫ U, W U) ≤ ∫ U, W U * G U := by
    refine integral_mono (integrable_continuous_fun volume W.continuous)
      (integrable_continuous_fun volume (W.continuous.mul G.continuous)) (fun U => ?_)
    simpa only [mul_one] using mul_le_mul_of_nonneg_left (hG U) (secondPrior_pos n β U).le
  have htransfer : (∫ U, B U ∂fineLaw n (sourcedPrior n j β β' t T z)) ≤
      ∫ U, (G * B) U ∂μ := by
    rw [← hWG]
    change (∫ U, B U ∂WilsonBlockElimination.normalizedLaw volume (W * G)) ≤
      ∫ U, (G * B) U ∂WilsonBlockElimination.normalizedLaw volume W
    have hpos : ∀ U, 0 < (W * G) U := by
      rw [hWG]
      exact sourcedPrior_pos n j β β' t T z
    have hW : ∀ U, 0 < W U := secondPrior_pos n β
    rw [integral_normalizedLaw volume (W * G) hpos B,
      integral_normalizedLaw volume W hW (G * B)]
    simp only [expectation, ContinuousMap.mul_apply, mul_assoc]
    apply div_le_div_of_nonneg_left _ (partition_pos volume W (secondPrior_pos n β)) hZ
    exact integral_nonneg (fun U => mul_nonneg (secondPrior_pos n β U).le
      (mul_nonneg (zero_le_one.trans (hG U)) (hB0 U)))
  refine htransfer.trans ((integral_mono (integrable_continuous_fun μ (G * B).continuous)
    (integrable_continuous_fun μ (F.continuous.const_mul _)) hpoint).trans ?_)
  rw [integral_const_mul, Real.exp_add]
  exact mul_le_mul_of_nonneg_left hmoment (Real.exp_nonneg _)

private theorem fine_cutoff_le (n j : ℕ) {β β' t θ v : ℝ}
    (hβ : 0 < β) (hβ' : 0 ≤ β') (hβle : β' ≤ β) (ht : 0 ≤ t) (htmax : t ≤ sourceRate)
    (hθ : 0 < θ) (hv : 0 ≤ v) (hvmax : 2 * v ≤ secondWilsonRate / 2)
    (M : Finset (Site 4 (doubleIndex n))) (T : Finset (Plaquette 4 (doubleIndex n))) :
    (∫ U, physicalCutoff θ M U ∂fineLaw n (tiltedPrior n j β β' t T)) ≤
      Real.exp (-(v * β * (θ / 2) ^ 2 * M.card) +
        (secondEntropy / 2) * ((T.card : ℝ) + 6 * M.card)) := by
  let P := M ×ˢ (univ : Finset (Plane 4))
  let w : Plaquette 4 (doubleIndex n) → ℝ := fun p => if p ∈ P then 1 else 0
  have hw0 (p : Plaquette 4 (doubleIndex n)) : 0 ≤ w p := by unfold w; split_ifs <;> norm_num
  have hw1 (p : Plaquette 4 (doubleIndex n)) : w p ≤ 1 := by unfold w; split_ifs <;> norm_num
  have hsum (U : Field (doubleIndex n)) :
      (∑ p, w p * plaquetteAction p U) = ∑ p ∈ P, plaquetteAction p U := by
    simp only [w, ite_mul, one_mul, zero_mul, sum_ite_mem_eq]
  have hw : (∑ p, w p) = (6 : ℝ) * M.card := by
    simp only [w, sum_ite_mem_eq, sum_const, nsmul_eq_mul, mul_one, P, card_product,
      card_univ, show Fintype.card (Plane 4) = 6 by decide, Nat.cast_mul, Nat.cast_ofNat]
    ring
  have hZ : sourcedPrior n j β β' t T (fun _ => 0) = tiltedPrior n j β β' t T := by
    ext U
    simp [sourcedPrior, physicalSourceWeight]
  have hmark (U : Field (doubleIndex n)) : physicalCutoff θ M U ≤ Real.exp
      (-(v * β * (θ / 2) ^ 2 * M.card) +
        (secondWilsonRate / 2) * β * ∑ p, w p * plaquetteAction p U) := by
    have hcut := prod_cellBad_le_tilt hθ (mul_nonneg hv hβ.le) M U
    rw [markedCurvature_eq] at hcut
    refine hcut.trans (Real.exp_le_exp.mpr ?_)
    rw [hsum]
    have hkin : 0 ≤ ∑ p ∈ P, plaquetteAction p U := sum_nonneg (fun p _ => by
      rw [plaquetteAction_apply]
      exact (SU2WilsonBlockIntegration.potential_bounds _).1)
    have hvβ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hvmax hβ.le) hkin
    change -(v * β * (θ / 2) ^ 2 * M.card) + v * β *
      (2 * ∑ p ∈ P, plaquetteAction p U) ≤ _
    linarith only [hvβ]
  have h := fine_source_envelope_le n j hβ hβ' hβle ht htmax T (fun _ => 0) w
    (fun _ => le_rfl) hw0 hw1 (physicalCutoff θ M) (physicalCutoff_nonneg θ M)
    (a := -(v * β * (θ / 2) ^ 2 * M.card)) (by simpa only [sub_zero] using hmark)
  rwa [hZ, hw] at h

/-- The original physical cutoff under the actual outgoing Wilson law,
with the varying-trial normalization kept in the averaged observable.
The hypothesis prices the complete uncut denominator on the retained guard. -/
theorem averaged_varying_trial_cutoff_le (n j : ℕ) {β β' t θ v δ : ℝ}
    (hβ : 0 < β) (hβ' : 0 ≤ β') (hβle : β' ≤ β) (ht : 0 ≤ t) (htmax : t ≤ sourceRate)
    (hθ : 0 < θ) (hv : 0 ≤ v) (hvmax : 2 * v ≤ secondWilsonRate / 2)
    (M : Finset (Site 4 (doubleIndex n))) (T : Finset (Plaquette 4 (doubleIndex n)))
    (trial : C(Field n × Field (doubleIndex n), Field (doubleIndex n)))
    (guard : Set (Field n)) (hguard : MeasurableSet guard) :
    let W := tiltedPrior n j β β' t T
    let Z := coarseDensity n (4 * β) W
    let Zstar := marginal volume (matchedWeight n j β β' t T trial)
    let P := project n (4 * β) W (tiltedPrior_pos n j β β' t T) (physicalCutoff θ M)
    (∀ V ∈ guard, Z V ≤ Real.exp (δ * M.card) * Zstar V) →
      (∫ V in guard, Z V / Zstar V * P V ∂coarseLaw n (4 * β) W) ≤
        Real.exp ((δ - v * β * (θ / 2) ^ 2) * M.card +
          (secondEntropy / 2) * ((T.card : ℝ) + 6 * M.card)) := by
  intro W Z Zstar P hcomp
  have hW := tiltedPrior_pos n j β β' t T
  have hZ := coarseDensity_pos n (4 * β) W hW
  have hZstar := marginal_pos volume _ (matchedWeight_pos n j β β' t T trial)
  have hP (V : Field n) : 0 ≤ P V := by
    dsimp only [P]
    rw [← integral_conditionalLaw n (4 * β) W hW (physicalCutoff θ M) V]
    exact integral_nonneg (physicalCutoff_nonneg θ M)
  let ν := coarseLaw n (4 * β) W
  let _ : IsProbabilityMeasure ν := coarseLaw_probability n (4 * β) W hW
  have hI := integrable_continuous_fun ν
    ((Z.continuous.div Zstar.continuous (fun V => (hZstar V).ne')).mul P.continuous)
  have hJ := integrable_continuous_fun ν (P.continuous.const_mul (Real.exp (δ * M.card)))
  have hle := setIntegral_mono_on hI.integrableOn hJ.integrableOn hguard (fun V hV =>
    mul_le_mul_of_nonneg_right ((div_le_iff₀ (hZstar V)).mpr (hcomp V hV)) (hP V))
  refine hle.trans ((setIntegral_le_integral hJ (Filter.Eventually.of_forall (fun V =>
    mul_nonneg (Real.exp_nonneg _) (hP V)))).trans ?_)
  have hPint : (∫ V, P V ∂ν) = ∫ U, physicalCutoff θ M U ∂fineLaw n W := by
    change (∫ V, P V ∂WilsonBlockElimination.normalizedLaw volume Z) =
      ∫ U, physicalCutoff θ M U ∂WilsonBlockElimination.normalizedLaw volume W
    rw [integral_normalizedLaw volume Z hZ P,
      integral_normalizedLaw volume W hW (physicalCutoff θ M)]
    exact expectation_project n (4 * β) W hW _
  rw [integral_const_mul, hPint]
  refine (mul_le_mul_of_nonneg_left
    (fine_cutoff_le n j hβ hβ' hβle ht htmax hθ hv hvmax M T) (Real.exp_nonneg _)).trans ?_
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  ring_nf
  rfl

/-- At the thermal radius half the physical price remains once the
denominator comparison and the six face entropies fit the other half. -/
theorem averaged_thermal_cutoff_le (n j : ℕ) {β β' t p v δ : ℝ}
    (hβ : 0 < β) (hβ' : 0 ≤ β') (hβle : β' ≤ β) (ht : 0 ≤ t) (htmax : t ≤ sourceRate)
    (hp : 0 < p) (hv : 0 ≤ v) (hvmax : 2 * v ≤ secondWilsonRate / 2)
    (hspend : δ + 3 * secondEntropy ≤ v * p ^ 2 / 8)
    (M : Finset (Site 4 (doubleIndex n))) (T : Finset (Plaquette 4 (doubleIndex n)))
    (guard : Set (Field n)) (hguard : MeasurableSet guard) :
    let trial := resetMarkedLinks M
    let W := tiltedPrior n j β β' t T
    let Z := coarseDensity n (4 * β) W
    let Zstar := marginal volume (matchedWeight n j β β' t T trial)
    let P := project n (4 * β) W (tiltedPrior_pos n j β β' t T)
      (physicalCutoff (p / Real.sqrt β) M)
    (∀ V ∈ guard, Z V ≤ Real.exp (δ * M.card) * Zstar V) →
      (∫ V in guard, Z V / Zstar V * P V ∂coarseLaw n (4 * β) W) ≤
        Real.exp (-(v * p ^ 2 / 8) * M.card + (secondEntropy / 2) * T.card) := by
  intro trial W Z Zstar P hcomp
  have hθ := div_pos hp (Real.sqrt_pos.2 hβ)
  have h := averaged_varying_trial_cutoff_le n j hβ hβ' hβle ht htmax hθ hv hvmax
    M T trial guard hguard hcomp
  refine h.trans (Real.exp_le_exp.mpr ?_)
  have hscale : v * β * (p / Real.sqrt β / 2) ^ 2 = v * p ^ 2 / 4 := by
    rw [div_pow, div_pow, Real.sq_sqrt hβ.le]
    field_simp [hβ.ne']
    ring
  rw [hscale]
  nlinarith only [mul_le_mul_of_nonneg_right hspend (show 0 ≤ (M.card : ℝ) by positivity)]

open WilsonMatchedCollar (collarActual collarReference collarReference_pos collarClassicalTrial
  outgoingCost exp_neg_outgoingCost_eq trialMatchedWeight reverse_collar_partition_ge_of_negative_cost
  trialMatchedWeight_collar_apply)
open SU2WilsonAveragedLaplace (History relativeDensity linkCount)
open SU2WilsonAveragedKernel (rho rho_pos)

private def completedReference (n : ℕ) : C(Field (doubleIndex n), ℝ) :=
  ⟨integerEnergy 1 univ, by fun_prop⟩

/-- The two incoming kernels read the marked trial and the outgoing
kernel reads the original current field. -/
def classicalResetCost (n : ℕ) (V : Field n) (M : Finset (Site 4 (doubleIndex n))) :
    C(Field (doubleIndex n) × History (doubleIndex n) 1, ℝ) :=
  collarClassicalTrial n 1 V (ContinuousMap.id _) (completedReference n)
    ((resetMarkedLinks M).curry V)

/-- A strict classical trial forces an exponential reverse denominator
ratio for the literal uncut weights at the second Wilson marginal. The
coupling threshold in this implication is for the given finite geometry. -/
theorem reverse_denominator_ge_of_negative_reset_cost (n : ℕ) (V : Field n)
    (M : Finset (Site 4 (doubleIndex n)))
    (w : Field (doubleIndex n) × History (doubleIndex n) 1) {δ : ℝ}
    (hδ : 0 < δ) (hw : classicalResetCost n V M w ≤ -δ) :
    ∃ B > 0, ∀ β ≥ B,
      Real.exp (β * δ / 2) ≤
        marginal volume (matchedWeight n 1 β β 0 ∅ (resetMarkedLinks M)) V /
          coarseDensity n (4 * β) (tiltedPrior n 1 β β 0 ∅) V := by
  let U := ContinuousMap.id (Field (doubleIndex n))
  let E := completedReference n
  let trial := (resetMarkedLinks M).curry V
  obtain ⟨B, hB, h⟩ := reverse_collar_partition_ge_of_negative_cost
    volume n 1 V U E trial w hδ hw
  refine ⟨B, hB, fun β hβ => ?_⟩
  let A := collarActual n 1 β V U
  let R := collarReference n β V U E
  let P := trialMatchedWeight A R (collarReference_pos n β V U E) trial
  let W := tiltedPrior n 1 β β 0 ∅
  let Z := coarseDensity n (4 * β) W
  let Zstar := marginal volume (matchedWeight n 1 β β 0 ∅ (resetMarkedLinks M))
  let k := rho (4 * β) (1 : ℍ) 1
  let b := k ^ linkCount (doubleIndex n) 1 * k ^ Fintype.card (Link 4 n)
  have hb : 0 < b := mul_pos (pow_pos (rho_pos _ _ _) _) (pow_pos (rho_pos _ _ _) _)
  have hW (u : Field (doubleIndex n)) : W u = secondPrior n β u := by
    simp [W, tiltedPrior, windingWeight]
  have hPrior (u : Field (doubleIndex n)) :
      relativeDensity (doubleIndex n) 1 β 4 u =
        secondPrior n β u / k ^ linkCount (doubleIndex n) 1 := rfl
  have hA : (∫ u, A u) = Z V / b := by
    calc
      _ = ∫ u, (W u * SU2WilsonAveragedBlock.density n (4 * β) (V,u)) / b := by
        apply integral_congr_ae (ae_of_all _ (fun u => ?_))
        change relativeDensity (doubleIndex n) 1 β 4 u *
          Real.exp (-outgoingCost n (4 * β) V u) = _
        rw [hPrior, exp_neg_outgoingCost_eq, hW]
        exact div_mul_div_comm _ _ _ _
      _ = _ := integral_div _ _
  have hP : (∫ u, P u) = Zstar V / b := by
    calc
      _ = ∫ u, matchedWeight n 1 β β 0 ∅ (resetMarkedLinks M) (V,u) / b := by
        apply integral_congr_ae (ae_of_all _ (fun u => ?_))
        dsimp only [P, A, R]
        rw [trialMatchedWeight_collar_apply, sub_eq_add_neg, Real.exp_add,
          exp_neg_outgoingCost_eq, hPrior]
        change (secondPrior n β (trial u) / k ^ linkCount (doubleIndex n) 1) *
            (SU2WilsonAveragedBlock.density n (4 * β) (V,u) /
              k ^ Fintype.card (Link 4 n) * Real.exp (-(β * (E u - E (trial u))))) = _
        simp only [matchedWeight, windingWeight, ContinuousMap.coe_mk, zero_mul, Real.exp_zero,
          mul_one]
        have he : -(β * (E u - E (trial u))) =
            β * (integerEnergy 1 univ ((resetMarkedLinks M) (V,u)) - integerEnergy 1 univ u) := by
          change -(β * (integerEnergy 1 univ u -
            integerEnergy 1 univ ((resetMarkedLinks M) (V,u)))) = _
          ring
        have htrial : trial u = resetMarkedLinks M (V,u) := rfl
        rw [he, htrial, ← mul_assoc, div_mul_div_comm, div_mul_eq_mul_div]
        dsimp only [b]
        ring
      _ = _ := integral_div _ _
  have hβ' := h β hβ
  change Real.exp (β * δ / 2) ≤ (∫ u, P u) / ∫ u, A u at hβ'
  rw [hA, hP, div_div_div_cancel_right₀ hb.ne'] at hβ'
  exact hβ'

end Mettapedia.QuantumTheory.YangMills.WilsonVaryingTrialSource
