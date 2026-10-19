import MettapediaNS.CIVOriginalRescaling

/-!
# Actual component derivatives in radial--axial coordinates

Here the meridian variable is the signed radius `r`, not `s = r^2/2`.
The components are restrictions of one Cartesian vector field. The
chain rules retain the different radial and axial scales through order
two and require smoothness only near the actual sampled point.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section

namespace Mettapedia.FluidDynamics.NavierStokes.CIVComponentRescaling

open Set Filter Function MeasureTheory Metric
open CIVCirculation CIVPartialDiffusion
open _root_.NavierStokes.ProblemStatement
open _root_.NavierStokes.AxisymmetricFields (Profile ProfilePoint projection)
open _root_.NavierStokes.AxisymmetricResidual (pack)
open scoped Topology ContDiff

/-- Restriction of a genuine Cartesian component to a meridian. -/
def component (v : VelocityField) (i : Fin 3) : Profile :=
  fun p => v (p.1, pack p.2.1 0 p.2.2) i

/-- Unlike the radial-energy sampling, physical radius scales by `ℓ`. -/
def sample (ℓ δ c : ℝ) (p : ProfilePoint) : ProfilePoint :=
  (ℓ ^ 2 * p.1, (ℓ * p.2.1, c + ℓ / δ * p.2.2))

def scaled (ℓ δ c a : ℝ) (f : Profile) : Profile := fun p => a * f (sample ℓ δ c p)

/-- The normalized component is evaluated on the same Cartesian
sample already used for circulation and the original-fluid force. -/
theorem scaled_component_eq (v : VelocityField) (i : Fin 3)
    (ℓ δ c a : ℝ) (p : ProfilePoint) :
    scaled ℓ δ c a (component v i) p =
      a * v (ℓ ^ 2 * p.1, physicalSample ℓ δ c p.2) i := rfl

private def sampleLinear (ℓ δ : ℝ) : ProfilePoint →L[ℝ] ProfilePoint :=
  ((ℓ ^ 2) • ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).prod
    ((ℓ • (ContinuousLinearMap.fst ℝ ℝ ℝ).comp
      (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).prod
      ((ℓ / δ) • (ContinuousLinearMap.snd ℝ ℝ ℝ).comp
        (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))))

private theorem sample_hasFDerivAt (ℓ δ c : ℝ) (p : ProfilePoint) :
    HasFDerivAt (sample ℓ δ c) (sampleLinear ℓ δ) p := by
  exact ((hasFDerivAt_fst (𝕜 := ℝ) (p := p)).const_mul (ℓ ^ 2)).prodMk
    ((((hasFDerivAt_snd (𝕜 := ℝ) (p := p)).fst).const_mul ℓ).prodMk
      ((((hasFDerivAt_snd (𝕜 := ℝ) (p := p)).snd).const_mul (ℓ / δ)).const_add c))

/-- The two actual spatial directions keep time fixed. -/
def spaceDirection (j : Fin 2) : ProfilePoint :=
  if j = 0 then (0, (1, 0)) else (0, (0, 1))

def spaceScale (ℓ δ : ℝ) (j : Fin 2) : ℝ := if j = 0 then ℓ else ℓ / δ

private theorem sampleLinear_spaceDirection (ℓ δ : ℝ) (j : Fin 2) :
    sampleLinear ℓ δ (spaceDirection j) = spaceScale ℓ δ j • spaceDirection j := by
  fin_cases j <;> simp [sampleLinear, spaceDirection, spaceScale]

/-- First derivatives of the actual pullback, with local rather than
global smoothness of the original component. -/
theorem directional_scaled {f : Profile} {ℓ δ c a : ℝ} {p : ProfilePoint}
    (hf : DifferentiableAt ℝ f (sample ℓ δ c p)) (j : Fin 2) :
    directional (spaceDirection j) (scaled ℓ δ c a f) p =
      a * spaceScale ℓ δ j * directional (spaceDirection j) f (sample ℓ δ c p) := by
  have hd := ((hf.hasFDerivAt.comp p (sample_hasFDerivAt ℓ δ c p)).const_mul a).fderiv
  simp only [Function.comp_apply] at hd
  unfold directional
  change fderiv ℝ (fun q => a * f (sample ℓ δ c q)) p _ = _
  rw [hd]
  simp only [ContinuousLinearMap.comp_apply, smul_apply, smul_eq_mul,
    sampleLinear_spaceDirection, map_smul]
  ring

private theorem directional_contDiffAt {f : Profile} {p : ProfilePoint}
    (hf : ContDiffAt ℝ 2 f p) (j : Fin 2) :
    ContDiffAt ℝ 1 (directional (spaceDirection j) f) p :=
  (hf.fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const

/-- All four second spatial derivatives, including both mixed orders,
are derivatives of the same sampled function. No formal jet is assumed. -/
theorem second_directional_scaled {f : Profile} {ℓ δ c a : ℝ} {p : ProfilePoint}
    (hf : ContDiffAt ℝ 2 f (sample ℓ δ c p)) (i j : Fin 2) :
    directional (spaceDirection i) (directional (spaceDirection j) (scaled ℓ δ c a f)) p =
      a * spaceScale ℓ δ i * spaceScale ℓ δ j *
        directional (spaceDirection i) (directional (spaceDirection j) f) (sample ℓ δ c p) := by
  have hnear : ∀ᶠ q in 𝓝 p, ContDiffAt ℝ 2 f (sample ℓ δ c q) :=
    (sample_hasFDerivAt ℓ δ c p).continuousAt.tendsto.eventually (hf.eventually (by norm_num))
  have he : directional (spaceDirection j) (scaled ℓ δ c a f) =ᶠ[𝓝 p]
      scaled ℓ δ c (a * spaceScale ℓ δ j) (directional (spaceDirection j) f) := by
    filter_upwards [hnear] with q hq
    exact directional_scaled (hq.differentiableAt (by norm_num)) j
  change fderiv ℝ (directional (spaceDirection j) (scaled ℓ δ c a f)) p _ = _
  rw [he.fderiv_eq]
  change directional (spaceDirection i)
    (scaled ℓ δ c (a * spaceScale ℓ δ j) (directional (spaceDirection j) f)) p = _
  rw [directional_scaled ((directional_contDiffAt hf j).differentiableAt (by norm_num)) i]
  ring

/-- A local Cartesian C2 field supplies the component smoothness
needed by those chain rules, including at the signed-radius origin. -/
theorem component_contDiffAt {v : VelocityField} {a b r : ℝ} {p : ProfilePoint}
    (hv : ContDiffOn ℝ 2 v (CIVLocalCutoff.cylinder a b r))
    (hp : (p.1, pack p.2.1 0 p.2.2) ∈ CIVLocalCutoff.cylinder a b r) (i : Fin 3) :
    ContDiffAt ℝ 2 (component v i) p := by
  have hvp := hv.contDiffAt ((CIVLocalCutoff.cylinder_isOpen a b r).mem_nhds hp)
  have hm : ContDiff ℝ 2 (fun q : ProfilePoint => (q.1, pack q.2.1 0 q.2.2)) := by
    unfold pack
    fun_prop
  exact (projection i).contDiff.contDiffAt.comp p (hvp.comp p hm.contDiffAt)

/-- Spatial scaling exponents in squared-time units. -/
def spaceWeight (h : ℝ) (j : Fin 2) : ℝ := if j = 0 then 1 else 1 - 2 * h

theorem spaceScale_eq_rpow {ℓ : ℝ} (hℓ : 0 < ℓ) (h : ℝ) (j : Fin 2) :
    spaceScale ℓ (ℓ ^ (2 * h)) j = ℓ ^ spaceWeight h j := by
  fin_cases j
  · simp [spaceScale, spaceWeight]
  · simpa [spaceScale, spaceWeight] using CIVOriginalRescaling.axial_scale_eq_rpow hℓ h

/-- The original time singularity cancels its exact normalization. -/
theorem time_weight_cancellation {ℓ s : ℝ} (hℓ : 0 < ℓ) (hs : 0 < s) (γ : ℝ) :
    ℓ ^ (2 * γ) * (ℓ ^ 2 * s) ^ (-γ) = s ^ (-γ) := by
  rw [Real.mul_rpow (sq_nonneg ℓ) hs.le]
  have hpow : (ℓ ^ 2) ^ (-γ) = ℓ ^ (-(2 * γ)) := by
    rw [← Real.rpow_natCast ℓ 2, ← Real.rpow_mul hℓ.le]
    congr 1
    ring
  rw [hpow, ← mul_assoc, ← Real.rpow_add hℓ]
  simp

theorem normalized_bound {f C ℓ s γ : ℝ} (hℓ : 0 < ℓ) (hs : 0 < s)
    (hf : |f| ≤ C * (ℓ ^ 2 * s) ^ (-γ)) :
    |ℓ ^ (2 * γ) * f| ≤ C * s ^ (-γ) := by
  rw [abs_mul, abs_of_pos (Real.rpow_pos_of_pos hℓ _)]
  calc
    _ ≤ ℓ ^ (2 * γ) * (C * (ℓ ^ 2 * s) ^ (-γ)) :=
      mul_le_mul_of_nonneg_left hf (Real.rpow_nonneg hℓ.le _)
    _ = C * s ^ (-γ) := by rw [mul_left_comm, time_weight_cancellation hℓ hs]

/-- Normalization of every first spatial derivative. `α=1/2` is
radial velocity; `α=1/2+h` is axial velocity or swirl. -/
theorem first_weight (ℓ h α : ℝ) (hℓ : 0 < ℓ) (j : Fin 2) :
    ℓ ^ (2 * α) * spaceScale ℓ (ℓ ^ (2 * h)) j =
      ℓ ^ (2 * (α + spaceWeight h j / 2)) := by
  rw [spaceScale_eq_rpow hℓ, ← Real.rpow_add hℓ]
  congr 1
  ring

theorem second_weight (ℓ h α : ℝ) (hℓ : 0 < ℓ) (i j : Fin 2) :
    ℓ ^ (2 * α) * spaceScale ℓ (ℓ ^ (2 * h)) i * spaceScale ℓ (ℓ ^ (2 * h)) j =
      ℓ ^ (2 * (α + spaceWeight h i / 2 + spaceWeight h j / 2)) := by
  rw [first_weight ℓ h α hℓ i, spaceScale_eq_rpow hℓ, ← Real.rpow_add hℓ]
  congr 1
  ring

/-- Original CIV first-derivative bounds transfer without constants
depending on the scale or the chosen rectangle. -/
theorem first_derivative_bound {f : Profile} {ℓ h c α C s : ℝ} {p : ProfilePoint}
    (hℓ : 0 < ℓ) (hs : 0 < s)
    (hf : DifferentiableAt ℝ f (sample ℓ (ℓ ^ (2 * h)) c p)) (j : Fin 2)
    (hb : |directional (spaceDirection j) f (sample ℓ (ℓ ^ (2 * h)) c p)| ≤
      C * (ℓ ^ 2 * s) ^ (-(α + spaceWeight h j / 2))) :
    |directional (spaceDirection j) (scaled ℓ (ℓ ^ (2 * h)) c (ℓ ^ (2 * α)) f) p| ≤
      C * s ^ (-(α + spaceWeight h j / 2)) := by
  rw [directional_scaled hf, first_weight ℓ h α hℓ j]
  exact normalized_bound hℓ hs hb

/-- All original CIV second-derivative bounds retain their anisotropic
weights. The mixed derivatives are not replaced by independent data. -/
theorem second_derivative_bound {f : Profile} {ℓ h c α C s : ℝ} {p : ProfilePoint}
    (hℓ : 0 < ℓ) (hs : 0 < s)
    (hf : ContDiffAt ℝ 2 f (sample ℓ (ℓ ^ (2 * h)) c p)) (i j : Fin 2)
    (hb : |directional (spaceDirection i) (directional (spaceDirection j) f)
      (sample ℓ (ℓ ^ (2 * h)) c p)| ≤
      C * (ℓ ^ 2 * s) ^ (-(α + spaceWeight h i / 2 + spaceWeight h j / 2))) :
    |directional (spaceDirection i) (directional (spaceDirection j)
      (scaled ℓ (ℓ ^ (2 * h)) c (ℓ ^ (2 * α)) f)) p| ≤
      C * s ^ (-(α + spaceWeight h i / 2 + spaceWeight h j / 2)) := by
  rw [second_directional_scaled hf, second_weight ℓ h α hℓ i j]
  exact normalized_bound hℓ hs hb

/-- The swirl and axial components retain the stronger CIV time
weight; the radial component has weight one half. -/
def componentWeight (h : ℝ) (i : Fin 3) : ℝ := if i = 0 then 1 / 2 else 1 / 2 + h

theorem component_amplitude {ℓ : ℝ} (hℓ : 0 < ℓ) (h : ℝ) (i : Fin 3) :
    ℓ ^ (2 * componentWeight h i) = if i = 0 then ℓ else ℓ * ℓ ^ (2 * h) := by
  by_cases hi : i = 0
  · simp [componentWeight, hi]
  · have he : 2 * (1 / 2 + h) = 1 + 2 * h := by ring
    simp only [componentWeight, ite_eq_right hi]
    rw [he, Real.rpow_add hℓ, Real.rpow_one]

/-- Full original component bounds through order two transfer to the
same eventual sampled rectangle. The inputs are genuine derivatives
of one Cartesian field, including swirl, not independently supplied
rescaled components or derivative arrays. -/
theorem eventually_component_bounds {v : VelocityField} {ℓ c : ℕ → ℝ}
    {h r M C : ℝ}
    (hv : ContDiffOn ℝ 2 v (CIVLocalCutoff.cylinder (-(r ^ 2)) 0 r))
    (hbound : ∀ p : ProfilePoint,
      (p.1, pack p.2.1 0 p.2.2) ∈ CIVLocalCutoff.cylinder (-(r ^ 2)) 0 r →
      0 ≤ p.2.1 → ∀ i : Fin 3,
      |component v i p| ≤ C * (-p.1) ^ (-componentWeight h i) ∧
      (∀ j : Fin 2, |directional (spaceDirection j) (component v i) p| ≤
        C * (-p.1) ^ (-(componentWeight h i + spaceWeight h j / 2))) ∧
      (∀ j k : Fin 2, |directional (spaceDirection j)
        (directional (spaceDirection k) (component v i)) p| ≤
        C * (-p.1) ^ (-(componentWeight h i + spaceWeight h j / 2 + spaceWeight h k / 2))))
    (hℓ : ∀ n, 0 < ℓ n) (hℓ0 : Tendsto ℓ atTop (𝓝 0))
    (hh : 0 < h) (hhhalf : h < 1 / 2) (hmargin : M < r)
    (hc : ∀ᶠ n in atTop, |c n| ≤ M) {T b L : ℝ} (hb : 0 < b) :
    ∀ᶠ n in atTop, ∀ t ∈ Icc (-T) (-b), ∀ x ∈ CIVCirculationComparison.box L, ∀ i : Fin 3,
      let f := scaled (ℓ n) ((ℓ n) ^ (2 * h)) (c n)
        ((ℓ n) ^ (2 * componentWeight h i)) (component v i)
      |f (t, x)| ≤ C * (-t) ^ (-componentWeight h i) ∧
      (∀ j : Fin 2, |directional (spaceDirection j) f (t, x)| ≤
        C * (-t) ^ (-(componentWeight h i + spaceWeight h j / 2))) ∧
      (∀ j k : Fin 2, |directional (spaceDirection j) (directional (spaceDirection k) f) (t, x)| ≤
        C * (-t) ^ (-(componentWeight h i + spaceWeight h j / 2 + spaceWeight h k / 2))) := by
  filter_upwards [CIVOriginalRescaling.eventually_sample_mem_cylinder hℓ hℓ0 hh hhhalf hmargin hc hb]
    with n hn t ht x hx i
  have hpoint := hn t ht x hx
  have hp : ((sample (ℓ n) ((ℓ n) ^ (2 * h)) (c n) (t, x)).1,
      pack (sample (ℓ n) ((ℓ n) ^ (2 * h)) (c n) (t, x)).2.1 0
        (sample (ℓ n) ((ℓ n) ^ (2 * h)) (c n) (t, x)).2.2) ∈
      CIVLocalCutoff.cylinder (-(r ^ 2)) 0 r := hpoint
  have hsrc := hbound (sample (ℓ n) ((ℓ n) ^ (2 * h)) (c n) (t, x)) hp
    (mul_nonneg (hℓ n).le hx.1.1) i
  have hdiff := component_contDiffAt hv hp i
  have hs : 0 < -t := by linarith [ht.2]
  have he : -((ℓ n) ^ 2 * t) = (ℓ n) ^ 2 * (-t) := by ring
  simp only [sample, he] at hsrc
  refine ⟨normalized_bound (hℓ n) hs hsrc.1, ?_, ?_⟩
  · intro j
    exact first_derivative_bound (hℓ n) hs (hdiff.differentiableAt (by norm_num)) j (hsrc.2.1 j)
  · intro j k
    exact second_derivative_bound (hℓ n) hs hdiff j k (hsrc.2.2 j k)

/-- The actual mean swirl vanishes on the physical axis. This comes
from local vector equivariance, not an assigned profile value. -/
theorem mean_swirl_axis {u : VelocityField} {a b r t z : ℝ}
    (hu : ContDiffOn ℝ 1 u (CIVLocalCutoff.cylinder a b r))
    (ht : t ∈ Ioo a b) (hz : ‖pack 0 0 z‖ < r) :
    component (CIVAngularEquation.meanVelocity u) 1 (t, (0, z)) = 0 := by
  have he := CIVAngularLocal.mean_equivariant_on_cylinder hu ht hz Real.pi
  have hr : SwirlBudget.rot Real.pi (pack 0 0 z) = pack 0 0 z := by
    ext i
    fin_cases i <;> simp [SwirlBudget.rot]
  rw [hr] at he
  have hh := congrArg (fun q : Space => q 1) he
  simp only [SwirlBudget.rot, Real.cos_pi, Real.sin_pi] at hh
  change CIVAngularEquation.meanVelocity u (t, pack 0 0 z) 1 =
    0 * CIVAngularEquation.meanVelocity u (t, pack 0 0 z) 0 +
      (-1) * CIVAngularEquation.meanVelocity u (t, pack 0 0 z) 1 at hh
  change CIVAngularEquation.meanVelocity u (t, pack 0 0 z) 1 = 0
  linarith

end Mettapedia.FluidDynamics.NavierStokes.CIVComponentRescaling
