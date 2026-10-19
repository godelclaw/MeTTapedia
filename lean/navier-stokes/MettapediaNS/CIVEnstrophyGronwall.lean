import MettapediaNS.CIVEnstrophyTimePayment
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# One terminal-independent localized enstrophy bound

An explicit integrating factor absorbs the integrable swirl coefficient.
The constant is fixed at one initial slice and works up to every time
strictly before the candidate singular time. The fluid consumer derives
the differential inequality from the original unforced equation.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section

namespace Mettapedia.FluidDynamics.NavierStokes.CIVEnstrophyGronwall

open Set Filter Function MeasureTheory Metric InnerProductSpace
open _root_.NavierStokes.ProblemStatement
  (VelocityField PressureField navierStokesResidual spatialDivergence)
open SwirlBudget CIVAngularEquation CIVAngularCurl CIVAngularTensor CIVLocalQuadraticBound
open CIVAnnularPerturbation CIVEnstrophyTimePayment CIVWeightedPerturbation
open CIVRecedingPhysicalObservers
open EulerSmoothLimit
open scoped Topology ContDiff

private def factor (β L p c t : ℝ) : ℝ :=
  (-t) ^ β * Real.exp (L / (1 - p) * (-t) ^ (1 - p) - c * t)

private theorem factor_pos (β L p c : ℝ) {t : ℝ} (ht : t < 0) :
    0 < factor β L p c t :=
  mul_pos (Real.rpow_pos_of_pos (neg_pos.mpr ht) _) (Real.exp_pos _)

private theorem factor_hasDerivAt (β L p c : ℝ) (hp : p < 1) {t : ℝ} (ht : t < 0) :
    HasDerivAt (factor β L p c)
      (-(β / (-t) + L * (-t) ^ (-p) + c) * factor β L p c t) t := by
  have hs : 0 < -t := neg_pos.mpr ht
  have h0 : -t ≠ 0 := ne_of_gt hs
  have hp0 : 1 - p ≠ 0 := ne_of_gt (sub_pos.mpr hp)
  have hd := (hasDerivAt_id t).neg
  have hq := hd.rpow_const (p := β) (Or.inl h0)
  have hr := hd.rpow_const (p := 1 - p) (Or.inl h0)
  have he := ((hr.const_mul (L / (1 - p))).sub
    ((hasDerivAt_id t).const_mul c)).exp
  convert! hq.mul he using 1
  simp only [Pi.neg_apply, id_eq, Pi.sub_apply]
  dsimp only [factor]
  rw [Real.rpow_sub_one h0 β]
  have heq : (1 - p) - 1 = -p := by ring
  rw [heq]
  field_simp
  ring

/-- An integrable subcritical coefficient changes the finite initial
allowance, rather than the terminal power. The witness is
`Z(a)*(-a)^beta*exp(L*(-a)^(1-p)/(1-p)-c*a)`. -/
theorem power_bound {Z : ℝ → ℝ} {a β L p c : ℝ}
    (ha : a < 0) (hL : 0 ≤ L) (hp : p < 1) (hc : 0 ≤ c)
    (hZ : ∀ t ∈ Ico a 0, 0 ≤ Z t)
    (hd : ∀ t ∈ Ico a 0, HasDerivAt Z (deriv Z t) t)
    (hb : ∀ t ∈ Ico a 0,
      deriv Z t ≤ (β / (-t) + L * (-t) ^ (-p) + c) * Z t) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Ico a 0, Z t ≤ C * (-t) ^ (-β) := by
  let q := factor β L p c
  have hqa := (factor_pos β L p c ha).le
  refine ⟨Z a * q a, mul_nonneg (hZ a ⟨le_rfl, ha⟩) hqa, ?_⟩
  intro t ht
  have hmono : AntitoneOn (fun s => q s * Z s) (Icc a t) := by
    have hjet (s : ℝ) (hs : s ∈ Icc a t) :=
      (factor_hasDerivAt β L p c hp (hs.2.trans_lt ht.2)).mul
        (hd s ⟨hs.1, hs.2.trans_lt ht.2⟩)
    apply antitoneOn_of_deriv_nonpos (convex_Icc a t)
      (fun s hs => (hjet s hs).continuousAt.continuousWithinAt)
      (fun s hs => (hjet s (interior_subset hs)).differentiableAt.differentiableWithinAt)
    intro s hs
    have hs' : s ∈ Ico a 0 :=
      ⟨(interior_subset hs).1, (interior_subset hs).2.trans_lt ht.2⟩
    rw [(hjet s (interior_subset hs)).deriv]
    have hh := mul_le_mul_of_nonneg_left (hb s hs')
      (factor_pos β L p c hs'.2).le
    nlinarith only [hh]
  have hpaid := hmono (left_mem_Icc.mpr ht.1) (right_mem_Icc.mpr ht.1) ht.1
  have hq : (-t) ^ β ≤ q t := by
    have hs : 0 ≤ -t := (neg_pos.mpr ht.2).le
    have hpow : 0 ≤ L / (1 - p) * (-t) ^ (1 - p) := by positivity
    have hexp : 1 ≤ Real.exp (L / (1 - p) * (-t) ^ (1 - p) - c * t) :=
      Real.one_le_exp_iff.mpr (by nlinarith)
    change (-t) ^ β ≤ (-t) ^ β * Real.exp (L / (1 - p) * (-t) ^ (1 - p) - c * t)
    simpa only [mul_one] using
      mul_le_mul_of_nonneg_left hexp (Real.rpow_nonneg hs β)
  have hmain : (-t) ^ β * Z t ≤ Z a * q a :=
    (mul_le_mul_of_nonneg_right hq (hZ t ht)).trans (by simpa only [mul_comm] using hpaid)
  have hpw : 0 < (-t) ^ β := Real.rpow_pos_of_pos (neg_pos.mpr ht.2) β
  have hh := (le_div_iff₀ hpw).mpr (by simpa only [mul_comm] using hmain)
  simpa only [div_eq_mul_inv, Real.rpow_neg (neg_pos.mpr ht.2).le] using hh

/-- The same original unforced fluid has a single finite enstrophy
allowance on the entire terminal interval. The geometric observer and
uniform annulus are retained as inputs, not inferred from this estimate. -/
theorem original_power_bound {u : VelocityField} {p : PressureField}
    {a₀ a r ρ R η ε K : ℝ}
    (ha : a₀ < a) (ha0 : a < 0) (hR : 0 < R) (hRr : R < r) (hρR : ρ ≤ R)
    (hη : 0 ≤ η) (hηquarter : η ≤ 1 / 4) (hε : 0 ≤ ε) (hK : 0 ≤ K)
    (hu : ContDiffOn ℝ ∞ u (CIVLocalCutoff.cylinder a₀ 0 r))
    (hp : ∀ t ∈ Ioo a₀ 0,
      ContDiffOn ℝ 1 (fun y : Space => p (t, y)) (ball (0 : Space) r))
    (heq : ∀ t ∈ Ioo a₀ 0, ∀ y ∈ ball (0 : Space) r, navierStokesResidual u p t y = 0)
    (hdiv : ∀ t ∈ Ioo a₀ 0, ∀ y ∈ ball (0 : Space) r, spatialDivergence u t y = 0)
    (hE : ∀ᵐ z ∂volume.restrict (CIVLocalCutoff.cylinder a₀ 0 r), weightedDefect u z ≤ ε)
    (hsize : ∀ t ∈ Ico a 0, ∀ x ∈ closedBall (0 : Space) R,
      (-t) * physicalMeridionalSize (meanVelocity u)
        (t, (Real.sqrt (x 0 ^ 2 + x 1 ^ 2), x 2)) ≤ η)
    (hsource : ∀ t ∈ Ico a 0, ∀ x ∈ closedBall (0 : Space) R \ ball (0 : Space) ρ,
      ‖u (t, x)‖ ≤ K ∧ ‖fderiv ℝ (fun y => u (t, y)) x‖ ≤ K)
    {χ : Space → ℝ} (hχ : ContDiff ℝ ∞ χ) (hχrot : ∀ θ y, χ (rot θ y) = χ y)
    (hsχ : tsupport χ ⊆ closedBall (0 : Space) R)
    (hsgrad : tsupport (gradient χ) ⊆ closedBall (0 : Space) R \ ball (0 : Space) ρ) :
    let β := 2 * principalConstant (1 / 8) * (η + ε + ε ^ 2 + 32 * ε ^ 4)
    ∃ B : ℝ, 0 ≤ B ∧ ∀ t ∈ Ico a 0,
      vorticityEnergy χ (fun y => u (t, y)) + annularAllowance χ K ≤ B * (-t) ^ (-β) := by
  obtain ⟨C, _, hY⟩ := original_differential_bound ha ha0 hR hRr hρR hη hηquarter hε hK
    hu hp heq hdiv hE hsize hsource hχ hχrot hsχ hsgrad
  let Y := fun t => vorticityEnergy χ (fun y => u (t, y))
  let A := annularAllowance χ K
  let Z := fun t => Y t + A
  let C₀ := principalConstant (1 / 8)
  let β := 2 * C₀ * (η + ε + ε ^ 2 + 32 * ε ^ 4)
  let L := 4 * C₀ * C ^ 2
  let c := 4 * C₀ + 48
  have hC₀ : 0 ≤ C₀ := by dsimp [C₀, principalConstant]; positivity
  have hA : 0 ≤ A := zero_le_one.trans (annularAllowance_ge_one χ hK)
  have hY0 (t : ℝ) : 0 ≤ Y t :=
    integral_nonneg (fun _ => mul_nonneg (sq_nonneg _) (sq_nonneg _))
  have hZ0 (t : ℝ) (_ht : t ∈ Ico a 0) : 0 ≤ Z t := add_nonneg (hY0 t) hA
  have hZd (t : ℝ) (ht : t ∈ Ico a 0) : HasDerivAt Z (deriv Z t) t :=
    ((hY t ht).1.add_const A).differentiableAt.hasDerivAt
  have hbound (t : ℝ) (ht : t ∈ Ico a 0) :
      deriv Z t ≤ (β / (-t) + L * (-t) ^ (-(2 * η)) + c) * Z t := by
    have hd := (hY t ht).1.add_const A
    have hineq := (hY t ht).2
    have hM : 0 ≤ vorticityGradientEnergy χ (fun y => u (t, y)) :=
      integral_nonneg (fun x => mul_nonneg (sq_nonneg _) (CIVWeightedAngularTensor.derivativeSq_nonneg _ x))
    have hpay := mul_nonneg (show 0 ≤ c by dsimp [c]; positivity) (hY0 t)
    rw [hd.deriv]
    dsimp only [Z, Y, A, β, L, c, C₀] at hpay ⊢
    dsimp only at hineq
    ring_nf at hineq hpay ⊢
    linarith only [hineq, hpay, hM]
  exact power_bound ha0 (show 0 ≤ L by dsimp [L]; positivity)
    (show 2 * η < 1 by linarith) (show 0 ≤ c by dsimp [c]; positivity) hZ0 hZd hbound

end Mettapedia.FluidDynamics.NavierStokes.CIVEnstrophyGronwall
