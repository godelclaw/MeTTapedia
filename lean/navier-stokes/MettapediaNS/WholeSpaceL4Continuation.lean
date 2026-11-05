import MettapediaNS.WholeSpaceEnstrophyContinuation

/-!
# Whole-space continuation from a velocity `L⁴` bound

Integration by parts leaves the undifferentiated velocity in the first-order
energy production. The existing `L⁴` interpolation estimate and Young's
inequality give `E₁' + ν E₂ ≤ C ν⁻⁷ ‖u‖₄⁸ E₁`. Thus a velocity bound chosen
uniformly over all solution prefixes gives the gradient-energy bound accepted
by `WholeSpaceEnstrophyContinuation`.

This is a conditional continuation implication. It does not supply a velocity
bound from arbitrary initial data.
-/

set_option autoImplicit false
noncomputable section

namespace Mettapedia.FluidDynamics.NavierStokes.WholeSpaceL4Continuation

open Set MeasureTheory InnerProductSpace EulerSmoothLimit EulerLpTranslation
  EulerLpTranslation.SmoothL2Field EulerOrdinarySobolev EulerMeanSolenoidal
  EulerMeanClassical EulerVolterraConvolution EulerContinuousTimeIntegral
  WholeSpaceViscousEnergy WholeSpaceOrderEnergy WholeSpaceViscousFlow

/-- Transport is skew under an arbitrary pair of smooth test fields. -/
theorem advection_skew_pair (C D F : SmoothL2Field Space)
    (hdiv : ∀ x, divergence C.field x = 0) :
    ⟪(advectionField C D).toLp, F.toLp⟫_ℝ =
      -⟪(advectionField C F).toLp, D.toLp⟫_ℝ := by
  have h := advection_inner_zero C (addField D F) hdiv
  rw [advection_add_right, toLp_addField, toLp_addField,
    inner_add_left, inner_add_right, inner_add_right,
    advection_inner_zero C D hdiv, advection_inner_zero C F hdiv] at h
  linarith

/-- Move a differentiated velocity off the receiving field without discarding
the solenoidal cancellation. -/
theorem commutator_pairing_one (u : SmoothL2Field Space)
    (hu : u.toLp ∈ solenoidalSpace) (w : Fin 1 → Fin 3) :
    |⟪(transportCommutator u u w).toLp, (wordField u w).toLp⟫_ℝ| ≤
      3 * (lpNorm u.field 4 volume * Real.sqrt (quarticEnergy 1 u) *
        Real.sqrt (orderEnergy 2 u)) := by
  let D := wordField u w
  have hD : D.toLp ∈ solenoidalSpace := word_solenoidal u hu w
  have hdiv : ∀ x, divergence D.field x = 0 :=
    solenoidal_representative_divergence _ hD _ D.smooth D.toLp_ae
  have hcomm : (transportCommutator u u w).toLp = (advectionField D u).toLp := by
    rw [word_one_eq w, transportCommutator_one]
    congr 1
  rw [hcomm, advection_skew_pair D u D hdiv, abs_neg]
  refine (advection_bound_442 u D D).trans ?_
  have hL : lpNorm D.field 4 volume ≤ Real.sqrt (quarticEnergy 1 u) :=
    Real.le_sqrt_of_sq_le (sq_lpNorm_four_le u w)
  have h2 (k : Fin 3) : ‖(D.directionalField (axis k)).toLp‖ ≤
      Real.sqrt (orderEnergy 2 u) := by
    simpa only [D, ← wordField_cons] using
      norm_le_sqrt_orderEnergy u (Fin.cons k w)
  calc _ ≤ ∑ _k : Fin 3, lpNorm u.field 4 volume *
        Real.sqrt (quarticEnergy 1 u) * Real.sqrt (orderEnergy 2 u) := by
          exact Finset.sum_le_sum fun k _ ↦
            mul_le_mul (mul_le_mul_of_nonneg_left hL lpNorm_nonneg) (h2 k)
              (norm_nonneg _) (mul_nonneg lpNorm_nonneg (Real.sqrt_nonneg _))
    _ = _ := by simp

/-- The unabsorbed first-order production with velocity in `L⁴`. -/
theorem orderProduction_one_le (ν : ℝ) (u P : SmoothL2Field Space)
    (hdiv : ∀ x, divergence u.field x = 0)
    (hu : u.toLp ∈ solenoidalSpace) (hP : P.toLp ∈ gradientSpace) :
    orderProduction 1 u (navierStokesRhs ν u P) ≤
      18 * lpNorm u.field 4 volume * Real.sqrt (quarticEnergy 1 u) *
        Real.sqrt (orderEnergy 2 u) - 2 * ν * orderEnergy 2 u := by
  rw [orderProduction_navierStokesRhs 1 ν u P hdiv hu hP]
  have hc := Finset.sum_le_sum (s := Finset.univ)
    (fun w _ ↦ (neg_le_abs _).trans (commutator_pairing_one u hu w))
  simp only [Finset.sum_neg_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fun, Fintype.card_fin, pow_one, nsmul_eq_mul] at hc
  norm_num only [Nat.reduceAdd, Nat.cast_ofNat] at hc ⊢
  nlinarith only [hc]

/-- An eighth-power form of Young's inequality, avoiding fractional powers. -/
theorem eight_mul_seventh_mul_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    8 * a ^ 7 * b ≤ (a + b) ^ 8 := by
  have he : (a + b) ^ 8 = 8 * a ^ 7 * b +
      (a ^ 8 + 28 * a ^ 6 * b ^ 2 + 56 * a ^ 5 * b ^ 3 +
        70 * a ^ 4 * b ^ 4 + 56 * a ^ 3 * b ^ 5 +
        28 * a ^ 2 * b ^ 6 + 8 * a * b ^ 7 + b ^ 8) := by ring
  rw [he]
  exact le_add_of_nonneg_right (by positivity)

/-- Absorb a production whose eighth power is bounded by `Q E F⁷`. -/
theorem absorb_eight {x Q E F ν : ℝ} (hx : 0 ≤ x) (hQ : 0 ≤ Q)
    (hE : 0 ≤ E) (hF : 0 ≤ F) (hν : 0 < ν)
    (h : x ^ 8 ≤ Q * E * F ^ 7) :
    x ≤ ν * F + Q / (8 * ν ^ 7) * E := by
  have hc : 0 ≤ Q / (8 * ν ^ 7) * E := by positivity
  have hy : 0 ≤ ν * F + Q / (8 * ν ^ 7) * E := by positivity
  refine (pow_le_pow_iff_left₀ hx hy (by norm_num : (8 : ℕ) ≠ 0)).mp (h.trans ?_)
  have h8 := eight_mul_seventh_mul_le (mul_nonneg hν.le hF) hc
  have he : 8 * (ν * F) ^ 7 * (Q / (8 * ν ^ 7) * E) = Q * E * F ^ 7 := by
    field_simp
  linarith

/-- The explicit first-order growth rate under a velocity `L⁴` cap. -/
def growthRate (ν M : ℝ) : ℝ :=
  (18 ^ 8 * 243 * sobolevReal ^ 6) / (8 * ν ^ 7) * M ^ 8

theorem growthRate_nonneg {ν : ℝ} (hν : 0 < ν) (M : ℝ) :
    0 ≤ growthRate ν M := by
  unfold growthRate
  have := sobolevReal_nonneg
  positivity

/-- The complete actual NS production, including its viscous dissipation. -/
theorem orderProduction_one_absorbed {ν : ℝ} (hν : 0 < ν)
    (u P : SmoothL2Field Space)
    (hdiv : ∀ x, divergence u.field x = 0)
    (hu : u.toLp ∈ solenoidalSpace) (hP : P.toLp ∈ gradientSpace) :
    orderProduction 1 u (navierStokesRhs ν u P) ≤
      -(ν * orderEnergy 2 u) + growthRate ν (lpNorm u.field 4 volume) * orderEnergy 1 u := by
  let x := 18 * lpNorm u.field 4 volume * Real.sqrt (quarticEnergy 1 u) *
    Real.sqrt (orderEnergy 2 u)
  let Q := 18 ^ 8 * 243 * sobolevReal ^ 6 * lpNorm u.field 4 volume ^ 8
  have hL0 : 0 ≤ lpNorm u.field 4 volume := lpNorm_nonneg
  have hx : 0 ≤ x := by dsimp [x]; positivity
  have hQ : 0 ≤ Q := by dsimp [Q]; positivity
  have hΛ := quarticEnergy_pow_four_le 1 u
  norm_num only [pow_one] at hΛ
  have he : x ^ 8 = 18 ^ 8 * lpNorm u.field 4 volume ^ 8 *
      quarticEnergy 1 u ^ 4 * orderEnergy 2 u ^ 4 := by
    dsimp [x]
    calc _ = 18 ^ 8 * lpNorm u.field 4 volume ^ 8 *
          (Real.sqrt (quarticEnergy 1 u) ^ 2) ^ 4 *
          (Real.sqrt (orderEnergy 2 u) ^ 2) ^ 4 := by ring
      _ = _ := by rw [Real.sq_sqrt (quarticEnergy_nonneg 1 u),
        Real.sq_sqrt (orderEnergy_nonneg 2 u)]
  have hp : x ^ 8 ≤ Q * orderEnergy 1 u * orderEnergy 2 u ^ 7 := by
    rw [he]
    calc _ ≤ 18 ^ 8 * lpNorm u.field 4 volume ^ 8 *
          (9 * (27 * sobolevReal ^ 6 * orderEnergy 1 u * orderEnergy 2 u ^ 3)) *
          orderEnergy 2 u ^ 4 := by gcongr
      _ = _ := by dsimp [Q]; ring
  have ha := absorb_eight hx hQ (orderEnergy_nonneg 1 u) (orderEnergy_nonneg 2 u) hν hp
  have hprod := orderProduction_one_le ν u P hdiv hu hP
  have hcoeff : Q / (8 * ν ^ 7) = growthRate ν (lpNorm u.field 4 volume) := by
    dsimp [Q, growthRate]
    ring
  rw [hcoeff] at ha
  change orderProduction 1 u (navierStokesRhs ν u P) ≤ _ at hprod
  change x ≤ _ at ha
  dsimp [x] at ha
  linarith

end Mettapedia.FluidDynamics.NavierStokes.WholeSpaceL4Continuation

namespace Mettapedia.FluidDynamics.NavierStokes.WholeSpaceViscousFlow

open Set MeasureTheory EulerSmoothLimit EulerLpTranslation EulerLpTranslation.SmoothL2Field
  EulerOrdinarySobolev EulerMeanSolenoidal EulerMeanClassical EulerVolterraConvolution
  EulerContinuousTimeIntegral WholeSpaceOrderEnergy WholeSpaceL4Continuation

namespace NSEvolution

variable {ν T : ℝ} {hT : 0 ≤ T}

/-- A uniform velocity `L⁴` bound gives an explicit gradient-energy bound
on the same actual solution interval. -/
theorem orderEnergy_one_le_of_l4 (U : NSEvolution ν T hT) (hν : 0 < ν) {M : ℝ}
    (hM : ∀ t, lpNorm (U.velocity t).field 4 volume ≤ M) (t : Icc (0 : ℝ) T) :
    orderEnergy 1 (U.velocity t) ≤
      orderEnergy 1 (U.velocity ⟨0, le_rfl, hT⟩) * Real.exp (growthRate ν M * t) := by
  have hprod (s : Icc (0 : ℝ) T) :
      orderProduction 1 (U.velocity s) (U.derivative s) ≤
        growthRate ν M * orderEnergy 1 (U.velocity s) := by
    rw [U.derivative_eq_navierStokesRhs]
    have h := orderProduction_one_absorbed hν (U.velocity s) _
      (U.velocity_divergence s) (U.solenoidal s) (U.gradient s)
    have hrate : growthRate ν (lpNorm (U.velocity s).field 4 volume) ≤ growthRate ν M := by
      unfold growthRate
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ lpNorm_nonneg (hM s) 8)
        (by positivity)
    have h2 := orderEnergy_nonneg 2 (U.velocity s)
    have h1 := mul_le_mul_of_nonneg_right hrate (orderEnergy_nonneg 1 (U.velocity s))
    nlinarith
  have h := variable_linear_stability T hT (extendPath T hT (U.orderEnergyPath 1))
    (fun r ↦ orderProduction 1 (U.velocity (projIcc 0 T hT r))
      (U.derivative (projIcc 0 T hT r)))
    (growthRate ν M) (ContinuousMap.const _ 1)
    ((U.orderEnergyPath 1).continuous.comp continuous_projIcc).continuousOn
    (fun r hr ↦ by
      have hd := U.orderEnergy_hasDerivWithinAt 1 ⟨r, hr.1, hr.2.le⟩
      simpa only [projIcc_of_mem hT (show r ∈ Icc 0 T from ⟨hr.1, hr.2.le⟩)] using hd)
    (fun r _ ↦ by
      simpa only [extendPath, ContinuousMap.const_apply, mul_one, orderEnergyPath,
        ContinuousMap.coe_mk] using hprod (projIcc 0 T hT r)) t
  rw [realIntegral_const, one_mul] at h
  simpa only [extendPath, projIcc_of_mem hT t.property,
    projIcc_of_mem hT (show (0 : ℝ) ∈ Icc 0 T from ⟨le_rfl, hT⟩), orderEnergyPath,
    ContinuousMap.coe_mk] using h

end NSEvolution

/-- A velocity cap is chosen before, and applies to, every actual solution
prefix from the fixed original datum. Such caps imply global continuation. -/
theorem hasNSEvolution_of_l4_bound {ν : ℝ} (hν : 0 < ν)
    (A : SmoothL2Field Space) (hA : A.toLp ∈ solenoidalSpace)
    (hbound : ∀ H, ∃ M, ∀ S (hS : 0 < S), S ≤ H → ∀ U : NSEvolution ν S hS.le,
      U.velocity ⟨0, le_rfl, hS.le⟩ = A → ∀ t, lpNorm (U.velocity t).field 4 volume ≤ M) :
    ∀ T, 0 < T → HasNSEvolution ν A T := by
  apply hasNSEvolution_of_orderOne_bound hν A hA
  intro H
  obtain ⟨M, hM⟩ := hbound H
  refine ⟨orderEnergy 1 A * Real.exp (growthRate ν M * H), ?_⟩
  intro S hS hSH U hUA t
  have h := U.orderEnergy_one_le_of_l4 hν (hM S hS hSH U hUA) t
  rw [hUA] at h
  exact h.trans (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (t.2.2.trans hSH)
      (growthRate_nonneg hν M))) (orderEnergy_nonneg 1 A))

end Mettapedia.FluidDynamics.NavierStokes.WholeSpaceViscousFlow

namespace Mettapedia.FluidDynamics.NavierStokes.WholeSpaceOfficial

open MeasureTheory EulerSmoothLimit EulerLpTranslation EulerMeanSolenoidal
  WholeSpaceViscousFlow
open Mettapedia.FluidDynamics.NavierStokes.OfficialWholeSpaceProblem

/-- Uniform original-data velocity `L⁴` caps imply the official whole-space
statement (A); the velocity caps themselves remain an explicit hypothesis. -/
theorem wholeSpaceStatementA_of_l4_bound
    (hbound : ∀ ν : ℝ, 0 < ν → ∀ A : SmoothL2Field Space, A.toLp ∈ solenoidalSpace →
      ∀ H, ∃ M, ∀ S (hS : 0 < S), S ≤ H → ∀ U : NSEvolution ν S hS.le,
        U.velocity ⟨0, le_rfl, hS.le⟩ = A → ∀ t, lpNorm (U.velocity t).field 4 volume ≤ M) :
    WholeSpaceStatementA :=
  wholeSpaceStatementA_of_global fun ν hν A hA ↦
    hasNSEvolution_of_l4_bound hν A hA (hbound ν hν A hA)

end Mettapedia.FluidDynamics.NavierStokes.WholeSpaceOfficial
