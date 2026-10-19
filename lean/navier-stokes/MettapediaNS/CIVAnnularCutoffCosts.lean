import MettapediaNS.CIVAnnularFieldBounds

/-!
# Literal cutoff costs paid from the original fluid's annulus

Only actual full-fluid C1 bounds on the annulus enter these prices.
The cutoff integrals and their constants are separate from the universal
principal stretching coefficients. Existence of a uniform terminal
annulus remains a distinct full-fluid regularity obligation.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section

namespace Mettapedia.FluidDynamics.NavierStokes.CIVAnnularCutoffCosts

open Set Filter Function MeasureTheory Metric
open _root_.NavierStokes.ProblemStatement (VelocityField SpaceTime coordinateVector)
open SwirlBudget AveragedSwirl CIVAngularEquation CIVAngularSmooth CIVAngularCurl CIVAngularTensor
open CIVLocalQuadraticBound CIVAnnularFieldBounds CIVWeightedCurlIBP
open EulerSmoothLimit EulerMeanSolenoidal EulerPacketCrossProduct
open scoped Topology ContDiff InnerProductSpace

/-- The literal quadratic cutoff-gradient cost. -/
def squareCost (χ : Space → ℝ) : ℝ := ∫ x, ‖gradient χ x‖ ^ 2

/-- The literal cost of the cutoff curl work. -/
def productCost (χ : Space → ℝ) : ℝ := ∫ x, |χ x| * ‖gradient χ x‖

theorem squareCost_nonneg (χ : Space → ℝ) : 0 ≤ squareCost χ :=
  integral_nonneg (fun _ => sq_nonneg _)

theorem productCost_nonneg (χ : Space → ℝ) : 0 ≤ productCost χ :=
  integral_nonneg (fun _ => mul_nonneg (abs_nonneg _) (norm_nonneg _))

private theorem square_integrable {χ : Space → ℝ} (hχ : ContDiff ℝ ∞ χ)
    (hc : HasCompactSupport χ) : Integrable (fun x => ‖gradient χ x‖ ^ 2) := by
  exact CIVCompactDivCurl.vector_sq_integrable (contDiff_gradient hχ).continuous
    (compactSupport_gradient hc)

private theorem product_integrable {χ : Space → ℝ} (hχ : ContDiff ℝ ∞ χ)
    (hc : HasCompactSupport χ) : Integrable (fun x => |χ x| * ‖gradient χ x‖) :=
  (hχ.continuous.abs.mul (contDiff_gradient hχ).continuous.norm).integrable_of_hasCompactSupport
    hc.abs.mul_right

private theorem cross_continuousOn {F G : Space → Space} {S : Set Space}
    (hF : ContinuousOn F S) (hG : ContinuousOn G S) :
    ContinuousOn (fun x => cross (F x) (G x)) S := by
  have hf (i : Fin 3) : ContinuousOn (fun x => F x i) S :=
    (EuclideanSpace.proj i).continuous.comp_continuousOn hF
  have hg (i : Fin 3) : ContinuousOn (fun x => G x i) S :=
    (EuclideanSpace.proj i).continuous.comp_continuousOn hG
  have hh : ContinuousOn (fun x => crossProduct (F x).ofLp (G x).ofLp) S := by
    apply continuousOn_pi.mpr
    intro i
    fin_cases i
    · change ContinuousOn (fun x => F x 1 * G x 2 - F x 2 * G x 1) S
      exact ((hf 1).mul (hg 2)).sub ((hf 2).mul (hg 1))
    · change ContinuousOn (fun x => F x 2 * G x 0 - F x 0 * G x 2) S
      exact ((hf 2).mul (hg 0)).sub ((hf 0).mul (hg 2))
    · change ContinuousOn (fun x => F x 0 * G x 1 - F x 1 * G x 0) S
      exact ((hf 0).mul (hg 1)).sub ((hf 1).mul (hg 0))
  exact (EuclideanSpace.equiv (𝕜 := ℝ) (ι := Fin 3)).symm.continuous.comp_continuousOn hh

private theorem integrable_inner_supported {f : Space → ℝ} {r R : ℝ}
    (hf : ContinuousOn f (ball (0 : Space) r)) (hRr : R < r)
    (hs : support f ⊆ closedBall (0 : Space) R) : Integrable f := by
  have hc : ContinuousOn f (closedBall (0 : Space) R) := hf.mono (fun x hx =>
    mem_ball_zero_iff.mpr ((mem_closedBall_zero_iff.mp hx).trans_lt hRr))
  exact (integrableOn_iff_integrable_of_support_subset hs).mp
    (hc.integrableOn_compact (isCompact_closedBall (0 : Space) R))

private theorem slice_contDiffOn {u : VelocityField} {a b r t : ℝ}
    (hu : ContDiffOn ℝ 1 u (CIVLocalCutoff.cylinder a b r)) (ht : t ∈ Ioo a b) :
    ContDiffOn ℝ 1 (fun y => u (t, y)) (ball (0 : Space) r) := by
  have hm : MapsTo (fun y : Space => (t, y)) (ball (0 : Space) r)
      (CIVLocalCutoff.cylinder a b r) := fun _ hx => ⟨ht, hx⟩
  exact hu.comp (f := fun y : Space => (t, y))
    (contDiff_const.prodMk contDiff_id).contDiffOn hm

private theorem slice_regularity {u : VelocityField} {a b r t : ℝ}
    (hu : ContDiffOn ℝ 1 u (CIVLocalCutoff.cylinder a b r)) (ht : t ∈ Ioo a b) :
    let U := fun y => u (t, y)
    let V := meanVel U
    ContDiffOn ℝ 1 U (ball (0 : Space) r) ∧
    ContDiffOn ℝ 1 V (ball (0 : Space) r) ∧
    ContDiffOn ℝ 1 (fun y => U y - V y) (ball (0 : Space) r) := by
  have hU := slice_contDiffOn hu ht
  have hV := slice_contDiffOn (meanVelocity_contDiffOn_cylinder hu) ht
  exact ⟨hU, hV, hU.sub hV⟩

private theorem continuousOn_curl {W : Space → Space} {r : ℝ}
    (hW : ContDiffOn ℝ 1 W (ball (0 : Space) r)) :
    ContinuousOn (curlField W) (ball (0 : Space) r) := by
  have he : curlField W = fun x => curlLinear (fderiv ℝ W x) :=
    funext fun x => (curlLinear_fderiv W x).symm
  rw [he]
  exact curlLinear.continuous.comp_continuousOn
    (hW.continuousOn_fderiv_of_isOpen isOpen_ball (by norm_num))

private theorem continuousOn_derivativeSq {V : Space → Space} {r : ℝ}
    (hV : ContDiffOn ℝ 1 V (ball (0 : Space) r)) :
    ContinuousOn (derivativeSq V) (ball (0 : Space) r) := by
  have hDV := hV.continuousOn_fderiv_of_isOpen isOpen_ball (by norm_num)
  apply continuousOn_finsetSum
  intro i _
  exact ((hDV.clm_apply continuousOn_const).norm.pow 2)

/-- The actual local observations are integrable; none is defined only
through a bound on an otherwise unverified Bochner integral. -/
theorem original_costs_integrable {u : VelocityField} {a b r t R : ℝ}
    (hu : ContDiffOn ℝ 1 u (CIVLocalCutoff.cylinder a b r))
    (ht : t ∈ Ioo a b) (hRr : R < r)
    {χ : Space → ℝ} (hχ : ContDiff ℝ ∞ χ) (hsχ : tsupport χ ⊆ closedBall (0 : Space) R) :
    let U := fun y => u (t, y)
    let V := meanVel U
    let W := fun y => U y - V y
    Integrable (fun x => ‖gradient χ x‖ ^ 2 * ‖V x‖ ^ 2) ∧
    Integrable (fun x => ‖gradient χ x‖ ^ 2 * derivativeSq V x) ∧
    Integrable (fun x => χ x * ⟪W x, cross (gradient χ x) (quadraticReceiver V W x)⟫_ℝ) := by
  let U := fun y => u (t, y)
  let V := meanVel U
  let W := fun y => U y - V y
  have hreg := slice_regularity hu ht
  have hV : ContDiffOn ℝ 1 V (ball (0 : Space) r) := hreg.2.1
  have hW : ContDiffOn ℝ 1 W (ball (0 : Space) r) := hreg.2.2
  have hDV := hV.continuousOn_fderiv_of_isOpen isOpen_ball (by norm_num)
  have hcurl : ContinuousOn (curlField W) (ball (0 : Space) r) := continuousOn_curl hW
  have hDSq : ContinuousOn (derivativeSq V) (ball (0 : Space) r) := continuousOn_derivativeSq hV
  have hrec : ContinuousOn (quadraticReceiver V W) (ball (0 : Space) r) := hDV.clm_apply hcurl
  have hgrad := (contDiff_gradient hχ).continuous
  have hzero (x : Space) (hx : x ∉ closedBall (0 : Space) R) :
      χ x = 0 ∧ gradient χ x = 0 := by
    have hh : x ∉ tsupport χ := fun h => hx (hsχ h)
    refine ⟨image_eq_zero_of_notMem_tsupport hh, ?_⟩
    ext i
    rw [EulerMeanHarmonic.gradient_coordinate]
    unfold EulerVectorCalculus.partialDerivative
    rw [fderiv_of_notMem_tsupport ℝ hh]
    simp
  have h0 : Integrable (fun x => ‖gradient χ x‖ ^ 2 * ‖V x‖ ^ 2) := integrable_inner_supported
    ((hgrad.norm.pow 2).continuousOn.mul (hV.continuousOn.norm.pow 2)) hRr
    (fun x hx => by
      by_contra hn
      have hh := (hzero x hn).2
      exact hx (by simp [hh]))
  have h1 : Integrable (fun x => ‖gradient χ x‖ ^ 2 * derivativeSq V x) :=
    integrable_inner_supported ((hgrad.norm.pow 2).continuousOn.mul hDSq) hRr
    (fun x hx => by
      by_contra hn
      exact hx (by simp [(hzero x hn).2]))
  have h2 : Integrable (fun x => χ x * ⟪W x, cross (gradient χ x) (quadraticReceiver V W x)⟫_ℝ) :=
    integrable_inner_supported
    (hχ.continuous.continuousOn.mul
      (hW.continuousOn.inner (cross_continuousOn hgrad.continuousOn hrec))) hRr
    (fun x hx => by
      by_contra hn
      exact hx (by simp [(hzero x hn).1]))
  exact ⟨h0, h1, h2⟩

/-- Explicit prices of all three literal cutoff terms, from one actual
full-fluid annular C1 bound. No terminal annulus is selected by this lemma. -/
theorem original_cutoff_cost_bounds {u : VelocityField} {a b r t ρ R K : ℝ}
    (hu : ContDiffOn ℝ 1 u (CIVLocalCutoff.cylinder a b r))
    (ht : t ∈ Ioo a b) (hR : 0 < R) (hRr : R < r) (hK : 0 ≤ K)
    (hsource : ∀ x ∈ closedBall (0 : Space) R \ ball (0 : Space) ρ,
      ‖u (t, x)‖ ≤ K ∧ ‖fderiv ℝ (fun y => u (t, y)) x‖ ≤ K)
    {χ : Space → ℝ} (hχ : ContDiff ℝ ∞ χ) (hsχ : tsupport χ ⊆ closedBall (0 : Space) R)
    (hsgrad : tsupport (gradient χ) ⊆ closedBall (0 : Space) R \ ball (0 : Space) ρ) :
    let U := fun y => u (t, y)
    let V := meanVel U
    let W := fun y => U y - V y
    cutoffVelocityEnergy χ V ≤ K ^ 2 * squareCost χ ∧
    cutoffDerivativeEnergy χ V ≤ 3 * K ^ 2 * squareCost χ ∧
    |boundaryWork χ V W| ≤ 24 * K ^ 3 * productCost χ := by
  let U := fun y => u (t, y)
  let V := meanVel U
  let W := fun y => U y - V y
  have hb := original_mean_fluctuation_bounds hu ht hR hRr hK hsource
  have hc : HasCompactSupport χ :=
    (isCompact_closedBall (0 : Space) R).of_isClosed_subset (isClosed_tsupport _) hsχ
  have hi := original_costs_integrable hu ht hRr hχ hsχ
  have h0 (x : Space) : ‖gradient χ x‖ ^ 2 * ‖V x‖ ^ 2 ≤ K ^ 2 * ‖gradient χ x‖ ^ 2 := by
    by_cases hx : x ∈ tsupport (gradient χ)
    · have hh := (sq_le_sq₀ (norm_nonneg _) hK).2 (hb x (hsgrad hx)).1
      nlinarith [mul_le_mul_of_nonneg_left hh (sq_nonneg ‖gradient χ x‖)]
    · rw [image_eq_zero_of_notMem_tsupport hx]
      simp
  have h1 (x : Space) : ‖gradient χ x‖ ^ 2 * derivativeSq V x ≤
      (3 * K ^ 2) * ‖gradient χ x‖ ^ 2 := by
    by_cases hx : x ∈ tsupport (gradient χ)
    · have hh := (hb x (hsgrad hx)).2.2.2.2.2
      nlinarith [mul_le_mul_of_nonneg_left hh (sq_nonneg ‖gradient χ x‖)]
    · rw [image_eq_zero_of_notMem_tsupport hx]
      simp
  have h2 (x : Space) : ‖χ x * ⟪W x, cross (gradient χ x) (quadraticReceiver V W x)⟫_ℝ‖ ≤
      (24 * K ^ 3) * (|χ x| * ‖gradient χ x‖) := by
    by_cases hx : x ∈ tsupport (gradient χ)
    · have hfield := hb x (hsgrad hx)
      have hrec : ‖quadraticReceiver V W x‖ ≤ K * (12 * K) :=
        ((fderiv ℝ V x).le_opNorm (curlField W x)).trans
          (mul_le_mul hfield.2.1 hfield.2.2.2.2.1 (norm_nonneg _) hK)
      have hcross := (cross_norm_le (gradient χ x) (quadraticReceiver V W x)).trans
        (mul_le_mul_of_nonneg_left hrec (norm_nonneg _))
      have hinner := (abs_real_inner_le_norm (W x) (cross (gradient χ x) (quadraticReceiver V W x))).trans
        (mul_le_mul hfield.2.2.1 hcross (norm_nonneg _) (by positivity))
      have hh := mul_le_mul_of_nonneg_left hinner (abs_nonneg (χ x))
      calc
        _ = |χ x| * |⟪W x, cross (gradient χ x) (quadraticReceiver V W x)⟫_ℝ| := by
          rw [Real.norm_eq_abs, abs_mul]
        _ ≤ |χ x| * ((2 * K) * (‖gradient χ x‖ * (K * (12 * K)))) := hh
        _ = _ := by ring
    · rw [image_eq_zero_of_notMem_tsupport hx]
      simp [EulerPacketCrossProduct.cross]
  have hR0 := integral_mono hi.1 ((square_integrable hχ hc).const_mul (K ^ 2)) h0
  have hR1 := integral_mono hi.2.1 ((square_integrable hχ hc).const_mul (3 * K ^ 2)) h1
  have hB := norm_integral_le_of_norm_le ((product_integrable hχ hc).const_mul (24 * K ^ 3))
    (Filter.Eventually.of_forall h2)
  rw [integral_const_mul] at hR0 hR1 hB
  exact ⟨hR0, hR1, hB⟩

end Mettapedia.FluidDynamics.NavierStokes.CIVAnnularCutoffCosts
