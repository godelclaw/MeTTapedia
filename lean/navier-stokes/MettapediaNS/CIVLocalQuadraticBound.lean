import MettapediaNS.CIVQuadraticIntegralBound
import MettapediaNS.CIVLocalAngularTensor
import MettapediaNS.CIVAngularSmooth

/-!
# Quadratic stretching of the original local fluid

The observations below are literal spatial integrals of genuine fields.
Local smooth extensions preserve their joint derivative germs on the
cutoff support. They need satisfy no fluid equation elsewhere.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section

namespace Mettapedia.FluidDynamics.NavierStokes.CIVLocalQuadraticBound

open Set Filter Function MeasureTheory Metric
open _root_.NavierStokes.ProblemStatement
  (VelocityField SpaceTime coordinateVector spatialDivergence spatialDerivative)
open SwirlBudget AveragedSwirl CIVAngularMean CIVAngularEquation CIVAngularLocal CIVAngularSmooth
open CIVAngularCurl CIVAngularTensor CIVCutoffDivCurl CIVWeightedCurlIBP CIVQuadraticIntegralBound
open EulerSmoothLimit EulerPacketCrossProduct
open scoped Topology ContDiff InnerProductSpace

def vorticityEnergy (χ : Space → ℝ) (V : Space → Space) : ℝ :=
  ∫ x, χ x ^ 2 * ‖curlField V x‖ ^ 2

def vorticityGradientEnergy (χ : Space → ℝ) (V : Space → Space) : ℝ :=
  ∫ x, χ x ^ 2 * derivativeSq (curlField V) x

def cutoffVelocityEnergy (χ : Space → ℝ) (V : Space → Space) : ℝ :=
  ∫ x, ‖gradient χ x‖ ^ 2 * ‖V x‖ ^ 2

def cutoffDerivativeEnergy (χ : Space → ℝ) (V : Space → Space) : ℝ :=
  ∫ x, ‖gradient χ x‖ ^ 2 * derivativeSq V x

def quadraticStretching (χ : Space → ℝ) (V W : Space → Space) : ℝ :=
  ∫ x, χ x ^ 2 * ⟪curlField W x, fderiv ℝ V x (curlField W x)⟫_ℝ

def boundaryWork (χ : Space → ℝ) (V W : Space → Space) : ℝ :=
  ∫ x, χ x * ⟪W x, cross (gradient χ x) (quadraticReceiver V W x)⟫_ℝ

private theorem curl_eventuallyEq {V G : Space → Space} {x : Space}
    (h : V =ᶠ[𝓝 x] G) : curlField V =ᶠ[𝓝 x] curlField G := by
  filter_upwards [h.fderiv (𝕜 := ℝ)] with y hy
  rw [← curlLinear_fderiv, ← curlLinear_fderiv, hy]

private theorem derivativeSq_congr {V G : Space → Space} {x : Space}
    (h : V =ᶠ[𝓝 x] G) : derivativeSq V x = derivativeSq G x := by
  simp only [derivativeSq, h.fderiv_eq]

private theorem integral_mul_congr_on_support {χ Z f g : Space → ℝ}
    (hZ : ∀ x ∉ tsupport χ, Z x = 0) (he : ∀ x ∈ tsupport χ, f x = g x) :
    (∫ x, Z x * f x) = ∫ x, Z x * g x := by
  apply integral_congr_ae
  filter_upwards [] with x
  by_cases hx : x ∈ tsupport χ
  · rw [he x hx]
  · rw [hZ x hx, zero_mul, zero_mul]

private theorem cutoff_sq_zero {χ : Space → ℝ} {x : Space}
    (hx : x ∉ tsupport χ) : χ x ^ 2 = 0 := by
  rw [image_eq_zero_of_notMem_tsupport hx]
  norm_num

private theorem cutoff_gradient_sq_zero {χ : Space → ℝ} {x : Space}
    (hx : x ∉ tsupport χ) : ‖gradient χ x‖ ^ 2 = 0 := by
  have he : gradient χ x = 0 := by
    ext i
    rw [EulerMeanHarmonic.gradient_coordinate]
    unfold EulerVectorCalculus.partialDerivative
    rw [fderiv_of_notMem_tsupport ℝ hx]
    simp
  rw [he, norm_zero, zero_pow (by norm_num)]

/-- A neighbourhood match preserves the true weighted curl energy. -/
theorem vorticityEnergy_congr {χ : Space → ℝ} {V G : Space → Space}
    (h : ∀ x ∈ tsupport χ, V =ᶠ[𝓝 x] G) : vorticityEnergy χ V = vorticityEnergy χ G := by
  apply integral_mul_congr_on_support (fun _ hx => cutoff_sq_zero hx)
  intro x hx
  rw [(curl_eventuallyEq (h x hx)).eq_of_nhds]

/-- Matching germs also preserve derivatives of the true curl field. -/
theorem vorticityGradientEnergy_congr {χ : Space → ℝ} {V G : Space → Space}
    (h : ∀ x ∈ tsupport χ, V =ᶠ[𝓝 x] G) :
    vorticityGradientEnergy χ V = vorticityGradientEnergy χ G := by
  apply integral_mul_congr_on_support (fun _ hx => cutoff_sq_zero hx)
  intro x hx
  exact derivativeSq_congr (curl_eventuallyEq (h x hx))

private theorem cutoffVelocityEnergy_congr {χ : Space → ℝ} {V G : Space → Space}
    (h : ∀ x ∈ tsupport χ, V =ᶠ[𝓝 x] G) : cutoffVelocityEnergy χ V = cutoffVelocityEnergy χ G := by
  apply integral_mul_congr_on_support (fun _ hx => cutoff_gradient_sq_zero hx)
  intro x hx
  rw [(h x hx).eq_of_nhds]

private theorem cutoffDerivativeEnergy_congr {χ : Space → ℝ} {V G : Space → Space}
    (h : ∀ x ∈ tsupport χ, V =ᶠ[𝓝 x] G) : cutoffDerivativeEnergy χ V = cutoffDerivativeEnergy χ G := by
  apply integral_mul_congr_on_support (fun _ hx => cutoff_gradient_sq_zero hx)
  exact fun x hx => derivativeSq_congr (h x hx)

private theorem quadraticStretching_congr {χ : Space → ℝ} {V W G H : Space → Space}
    (hv : ∀ x ∈ tsupport χ, V =ᶠ[𝓝 x] G) (hw : ∀ x ∈ tsupport χ, W =ᶠ[𝓝 x] H) :
    quadraticStretching χ V W = quadraticStretching χ G H := by
  apply integral_mul_congr_on_support (fun _ hx => cutoff_sq_zero hx)
  intro x hx
  rw [(curl_eventuallyEq (hw x hx)).eq_of_nhds, (hv x hx).fderiv_eq]

private theorem boundaryWork_congr {χ : Space → ℝ} {V W G H : Space → Space}
    (hv : ∀ x ∈ tsupport χ, V =ᶠ[𝓝 x] G) (hw : ∀ x ∈ tsupport χ, W =ᶠ[𝓝 x] H) :
    boundaryWork χ V W = boundaryWork χ G H := by
  apply integral_mul_congr_on_support (fun _ hx => image_eq_zero_of_notMem_tsupport hx)
  intro x hx
  unfold quadraticReceiver
  rw [(hw x hx).eq_of_nhds, (curl_eventuallyEq (hw x hx)).eq_of_nhds, (hv x hx).fderiv_eq]

/-- A genuine local pair inherits the universal estimate. The smooth
extension is joint, and solenoidality is used only in the physical region. -/
theorem bound_on_cylinder {v w : VelocityField} {a b r t R m p : ℝ}
    (hv : ContDiffOn ℝ ∞ v (CIVLocalCutoff.cylinder a b r))
    (hw : ContDiffOn ℝ ∞ w (CIVLocalCutoff.cylinder a b r))
    (ht : t ∈ Ioo a b) (hR : 0 < R) (hRr : R < r)
    (hdiv : ∀ x ∈ ball (0 : Space) r, spatialDivergence v t x = 0)
    {χ : Space → ℝ} (hχ : ContDiff ℝ ∞ χ) (hsχ : tsupport χ ⊆ closedBall (0 : Space) R)
    (hm : 0 ≤ m) (hp : 0 < p) (hwm : ∀ x ∈ tsupport χ, ‖w (t, x)‖ ≤ m) :
    let V := fun x => v (t, x)
    let W := fun x => w (t, x)
    |quadraticStretching χ V W| ≤
      p * (4 * vorticityGradientEnergy χ V + vorticityGradientEnergy χ W +
        8 * cutoffDerivativeEnergy χ V) +
      (18 / p) * m ^ 2 * (vorticityEnergy χ W + 4 * vorticityEnergy χ V +
        8 * cutoffVelocityEnergy χ V) + 2 * |boundaryWork χ V W| := by
  let α := (a + t) / 2
  let β := (t + b) / 2
  have ha : a < α := by dsimp [α]; linarith [ht.1]
  have hab : α < β := by dsimp [α, β]; linarith [ht.1, ht.2]
  have hb : β < b := by dsimp [β]; linarith [ht.2]
  have hta : α ≤ t := by dsimp [α]; linarith [ht.1]
  have htb : t ≤ β := by dsimp [β]; linarith [ht.2]
  obtain ⟨O, ho, hi, hs, _, g, hg, hug⟩ :=
    CIVLocalCutoff.exists_inner_cylinder_extension (⊤ : ℕ∞) (hv.prodMk hw)
      ha hab hb hR hRr
  let V := fun x => v (t, x)
  let W := fun x => w (t, x)
  let G := fun x => (g (t, x)).1
  let H := fun x => (g (t, x)).2
  let B : Set Space := {x | (t, x) ∈ O}
  have hB : IsOpen B := ho.preimage (continuous_const.prodMk continuous_id)
  have hχB : tsupport χ ⊆ B := fun x hx => hi ⟨⟨hta, htb⟩, hsχ hx⟩
  have hjet (x : Space) (hx : x ∈ B) : V =ᶠ[𝓝 x] G ∧ W =ᶠ[𝓝 x] H := by
    have hm : ∀ᶠ y in 𝓝 x, (t, y) ∈ O :=
      (continuous_const.prodMk continuous_id).continuousAt.preimage_mem_nhds (ho.mem_nhds hx)
    constructor
    · exact hm.mono (fun y hy => congrArg Prod.fst (hug hy))
    · exact hm.mono (fun y hy => congrArg Prod.snd (hug hy))
  have hG : ContDiff ℝ ∞ G := hg.fst.comp (contDiff_const.prodMk contDiff_id)
  have hH : ContDiff ℝ ∞ H := hg.snd.comp (contDiff_const.prodMk contDiff_id)
  have hdG (x : Space) (hx : x ∈ B) : divergence G x = 0 := by
    rw [divergence_eq_coordinate_sum, ← (hjet x hx).1.fderiv_eq]
    simpa only [spatialDivergence, spatialDerivative, coordinateVector, V] using hdiv x (hs hx).2
  have hc : HasCompactSupport χ :=
    (isCompact_closedBall (0 : Space) R).of_isClosed_subset (isClosed_tsupport _) hsχ
  have hvs (x : Space) (hx : x ∈ tsupport χ) : V =ᶠ[𝓝 x] G := (hjet x (hχB hx)).1
  have hws (x : Space) (hx : x ∈ tsupport χ) : W =ᶠ[𝓝 x] H := (hjet x (hχB hx)).2
  have hnorm (x : Space) (hx : x ∈ tsupport χ) : ‖H x‖ ≤ m := by
    rw [← (hws x hx).eq_of_nhds]
    exact hwm x hx
  change |quadraticStretching χ V W| ≤ _
  rw [quadraticStretching_congr hvs hws, vorticityGradientEnergy_congr hvs,
    vorticityGradientEnergy_congr hws, cutoffDerivativeEnergy_congr hvs,
    vorticityEnergy_congr hvs, vorticityEnergy_congr hws,
    cutoffVelocityEnergy_congr hvs, boundaryWork_congr hvs hws]
  exact quadratic_stretching_le_curl_energies χ G H hχ hc hG hH hB hχB hdG hm hp hnorm

/-- The pair is the original velocity's OWN angular mean and fluctuation. -/
theorem mean_bound_on_cylinder {u : VelocityField} {a b r t R m p : ℝ}
    (hu : ContDiffOn ℝ ∞ u (CIVLocalCutoff.cylinder a b r))
    (ht : t ∈ Ioo a b) (hR : 0 < R) (hRr : R < r)
    (hdiv : ∀ x ∈ ball (0 : Space) r, spatialDivergence u t x = 0)
    {χ : Space → ℝ} (hχ : ContDiff ℝ ∞ χ) (hsχ : tsupport χ ⊆ closedBall (0 : Space) R)
    (hm : 0 ≤ m) (hp : 0 < p)
    (hwm : ∀ x ∈ tsupport χ, ‖u (t, x) - meanVel (fun y => u (t, y)) x‖ ≤ m) :
    let U := fun x => u (t, x)
    let V := meanVel U
    let W := fun x => U x - V x
    |quadraticStretching χ V W| ≤
      p * (4 * vorticityGradientEnergy χ V + vorticityGradientEnergy χ W +
        8 * cutoffDerivativeEnergy χ V) +
      (18 / p) * m ^ 2 * (vorticityEnergy χ W + 4 * vorticityEnergy χ V +
        8 * cutoffVelocityEnergy χ V) + 2 * |boundaryWork χ V W| := by
  have hv := meanVelocity_contDiffOn_cylinder hu
  apply bound_on_cylinder (v := meanVelocity u) (w := fun q => u q - meanVelocity u q)
    hv (hu.sub hv) ht hR hRr
  · intro x hx
    exact mean_incompressible_on_cylinder (hu.of_le (by simp)) ht (mem_ball_zero_iff.mp hx) hdiv
  · exact hχ
  · exact hsχ
  · exact hm
  · exact hp
  · exact hwm

end Mettapedia.FluidDynamics.NavierStokes.CIVLocalQuadraticBound
