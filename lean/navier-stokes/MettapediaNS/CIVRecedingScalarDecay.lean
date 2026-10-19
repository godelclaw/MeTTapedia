import MettapediaNS.CIVRecedingScalarCompactness

/-!
# Remote-past decay of the same actual translated scalar

The original first component-derivative weights give two positive time
powers. Compactness is used at each fixed time before sending that time
to the remote past. The coarse compactness constant is not used as a
decay estimate, and no spatial radius enters the limiting price.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section

namespace Mettapedia.FluidDynamics.NavierStokes.CIVRecedingScalarDecay

open Set Filter Function MeasureTheory Metric
open _root_.NavierStokes.ProblemStatement
open _root_.NavierStokes.AxisymmetricFields (Profile ProfilePoint)
open CIVCirculation CIVComponentRescaling CIVPartialDiffusion CIVAngularEquation CIVAngularSmooth
open CIVRecedingGeometry CIVRecedingActual CIVRecedingPrices CIVRecedingScalarCompactness
open CIVRawPotentialVorticity
open scoped Topology ContDiff

def coefficientBound (C h b : ℝ) : ℝ := C * (b ^ (-(1 - h)) + b ^ (-(1 + h)))

theorem coefficientBound_tendsto_zero (C : ℝ) {h : ℝ} (hh : 0 < h) (hhhalf : h < 1 / 2) :
    Tendsto (coefficientBound C h) atTop (𝓝 0) := by
  have h1 := tendsto_rpow_neg_atTop (show 0 < 1 - h by linarith)
  have h2 := tendsto_rpow_neg_atTop (show 0 < 1 + h by linarith)
  unfold coefficientBound
  simpa only [zero_add, mul_zero] using (h1.add h2).const_mul C

/-- The full original jets retain decay that the coarse compactness
constant cannot provide. The same genuine curl numerator is used. -/
theorem scalar_bound_of_source {u g : VelocityField} (hg : ContDiff ℝ ∞ g)
    {ℓ a c r C h b ε t : ℝ} {x : Plane} (hℓ : 0 < ℓ)
    (hδ : (ℓ ^ (2 * h)) ^ 2 ≤ 1) (hC : 0 ≤ C)
    (D : SampleData u g ℓ (ℓ ^ (2 * h)) a c r C h b ε t x) :
    |actualScalar g ℓ (ℓ ^ (2 * h)) a c (t, x)| ≤ coefficientBound C h (-t) := by
  have ht : 0 < -t := by
    have hn := D.original_domain.1.2
    change ℓ ^ 2 * t < 0 at hn
    nlinarith [sq_pos_of_pos hℓ]
  have eV : componentWeight h 0 + spaceWeight h 1 / 2 = 1 - h := by
    norm_num [componentWeight, spaceWeight]
    ring
  have eW : componentWeight h 2 + spaceWeight h 0 / 2 = 1 + h := by
    norm_num [componentWeight, spaceWeight, show (2 : Fin 3) ≠ 0 by decide]
    ring
  have hV : |directional (spaceDirection 1)
      (translatedComponent g ℓ (ℓ ^ (2 * h)) a c 0) (t, x)| ≤ C * (-t) ^ (-(1 - h)) := by
    simpa only [translatedComponent, component_amplitude hℓ h 0, Fin.reduceEq, ite_true, eV]
      using (D.jets 0).2.1 1
  have hW : |directional (spaceDirection 0)
      (translatedComponent g ℓ (ℓ ^ (2 * h)) a c 2) (t, x)| ≤ C * (-t) ^ (-(1 + h)) := by
    simpa only [translatedComponent, component_amplitude hℓ h 2, Fin.reduceEq, ite_false, eW]
      using (D.jets 2).2.1 0
  rw [(actualScalar_curl_germ (p := (t, x)) hg ℓ (ℓ ^ (2 * h)) a c D.positive_radius.ne').eq_of_nhds]
  change |(ℓ ^ (2 * h)) ^ 2 * directional (spaceDirection 1)
    (translatedComponent g ℓ (ℓ ^ (2 * h)) a c 0) (t, x) -
    directional (spaceDirection 0) (translatedComponent g ℓ (ℓ ^ (2 * h)) a c 2) (t, x)| ≤ _
  have hp : 0 ≤ C * (-t) ^ (-(1 - h)) := by positivity
  calc
    _ ≤ |(ℓ ^ (2 * h)) ^ 2 * directional (spaceDirection 1)
        (translatedComponent g ℓ (ℓ ^ (2 * h)) a c 0) (t, x)| +
        |directional (spaceDirection 0) (translatedComponent g ℓ (ℓ ^ (2 * h)) a c 2) (t, x)| := abs_sub _ _
    _ = (ℓ ^ (2 * h)) ^ 2 * |directional (spaceDirection 1)
        (translatedComponent g ℓ (ℓ ^ (2 * h)) a c 0) (t, x)| +
        |directional (spaceDirection 0) (translatedComponent g ℓ (ℓ ^ (2 * h)) a c 2) (t, x)| := by
      rw [abs_mul, abs_of_nonneg (sq_nonneg (ℓ ^ (2 * h)))]
    _ ≤ C * (-t) ^ (-(1 - h)) + C * (-t) ^ (-(1 + h)) :=
      add_le_add ((mul_le_mul_of_nonneg_left hV (sq_nonneg _)).trans
        (mul_le_of_le_one_left hp hδ)) hW
    _ = _ := by unfold coefficientBound; ring

/-- Each point can discard its own finite source prefix before passing
to the SAME compact scalar limit. The limiting bound is spatially uniform. -/
theorem bound_of_compact_limit
    {u : VelocityField} {G : ℕ → VelocityField} {ℓ a c : ℕ → ℝ} {r C h ε T : ℝ}
    (hG : ∀ n, ContDiff ℝ ∞ (G n)) (hℓ : ∀ n, 0 < ℓ n) (hC : 0 ≤ C) (hT : T < 0)
    (hsmall : ∀ᶠ n in atTop, ((ℓ n) ^ (2 * h)) ^ 2 ≤ 1)
    {q : C(AncientDomain T, ℝ)} {σ : ℕ → ℕ} (hσ : StrictMono σ)
    (hlim : ∀ K, IsCompact K → TendstoUniformlyOn
      (fun n p => actualScalar (G (σ n)) (ℓ (σ n)) ((ℓ (σ n)) ^ (2 * h))
        (a (σ n)) (c (σ n)) p.1) q atTop K)
    (hsource : ∀ A L b : ℝ, 0 < b → ∀ᶠ n in atTop,
      ∀ t ∈ Icc (-A) (-b), ∀ x ∈ window L,
        SampleData u (G n) (ℓ n) ((ℓ n) ^ (2 * h)) (a n) (c n) r C h b ε t x) :
    ∀ p : AncientDomain T, |q p| ≤ coefficientBound C h (-p.1.1) := by
  intro p
  have ht : p.1.1 < 0 := p.2.trans_lt hT
  let L := |p.1.2.1| + |p.1.2.2| + 1
  have hx : p.1.2 ∈ window L := by
    constructor <;> apply abs_le.mp <;> dsimp only [L] <;>
      linarith [abs_nonneg p.1.2.1, abs_nonneg p.1.2.2]
  have hp := (hlim {p} isCompact_singleton).tendsto_at (mem_singleton p)
  have hb : ∀ᶠ n in atTop, |actualScalar (G (σ n)) (ℓ (σ n))
      ((ℓ (σ n)) ^ (2 * h)) (a (σ n)) (c (σ n)) p.1| ≤ coefficientBound C h (-p.1.1) := by
    filter_upwards [hσ.tendsto_atTop.eventually (hsource (-p.1.1) L (-p.1.1) (neg_pos.mpr ht)),
      hσ.tendsto_atTop.eventually hsmall] with n hn hd
    exact scalar_bound_of_source (hG (σ n)) (hℓ (σ n)) hd hC (hn p.1.1 (by simp) p.1.2 hx)
  exact le_of_tendsto hp.abs hb

theorem uniform_past_smallness {T C h : ℝ} (hh : 0 < h) (hhhalf : h < 1 / 2)
    {q : C(AncientDomain T, ℝ)} (hq : ∀ p, |q p| ≤ coefficientBound C h (-p.1.1)) :
    ∀ e > 0, ∃ S : ℝ, S < T ∧ ∀ p : AncientDomain T, p.1.1 ≤ S → |q p| ≤ e := by
  intro e he
  have hl : Tendsto (fun s : ℝ => coefficientBound C h (-s)) atBot (𝓝 0) :=
    (coefficientBound_tendsto_zero C hh hhhalf).comp tendsto_neg_atBot_atTop
  obtain ⟨R, hR⟩ := eventually_atBot.mp (hl.eventually (gt_mem_nhds he))
  refine ⟨min R (T - 1), by linarith [min_le_right R (T - 1)], ?_⟩
  intro p hp
  exact (hq p).trans (hR p.1.1 (hp.trans (min_le_left _ _))).le

end Mettapedia.FluidDynamics.NavierStokes.CIVRecedingScalarDecay
