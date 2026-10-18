import MettapediaNS.CIVScalarCompactness

/-!
# Compactness of actual unforced anisotropic rescalings

The original Cartesian equations are needed only eventually on each
sampled compact time interval. The smooth extensions of finitely many
earlier fields supply a finite residual bound there. They need not be
ancient solutions. The scalar limit is extracted, not supplied.

Viscosity one, globally smooth profile extensions, and the local CIV
field bounds remain explicit. This does not derive those bounds from
arbitrary initial data and does not yet identify the limiting weak PDE.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section

namespace Mettapedia.FluidDynamics.NavierStokes.CIVRescaledCompactness

open Set Function Filter Metric MeasureTheory
open CIVPotentialLift CIVPotentialRescaling CIVLiftedWeakEquation CIVScalarCompactness
open CIVAxisymmetricVorticity CIVPrelimitObservations CIVPartialDiffusion
open _root_.NavierStokes.AxisymmetricFields (Profile)
open _root_.NavierStokes.AxisymmetricResidual hiding lift
open _root_.NavierStokes.ProblemStatement
open scoped Topology ContDiff NNReal

private theorem bound_of_eventually_zero {X : Type*} [TopologicalSpace X]
    {K : Set X} (hK : IsCompact K) {f : ℕ → X → ℝ}
    (hf : ∀ n, ContinuousOn (f n) K)
    (hz : ∀ᶠ n in atTop, ∀ x ∈ K, f n x = 0) :
    ∃ M : ℝ≥0, ∀ n x, x ∈ K → |f n x| ≤ M := by
  classical
  obtain ⟨N, hN⟩ := eventually_atTop.mp hz
  choose C hC using fun n : Fin N => hK.exists_bound_of_continuousOn (hf n)
  let M : ℝ≥0 := ∑ n : Fin N, (C n).toNNReal
  refine ⟨M, ?_⟩
  intro n x hx
  by_cases hn : N ≤ n
  · rw [hN n hn x hx, abs_zero]
    exact M.coe_nonneg
  · let j : Fin N := ⟨n, lt_of_not_ge hn⟩
    have hs : (C j).toNNReal ≤ M :=
      Finset.single_le_sum (f := fun i : Fin N => (C i).toNNReal)
        (fun _ _ => bot_le) (Finset.mem_univ j)
    calc
      |f n x| ≤ C j := by simpa only [Real.norm_eq_abs] using hC j x hx
      _ ≤ ((C j).toNNReal : ℝ) := Real.le_coe_toNNReal _
      _ ≤ M := by exact_mod_cast hs

/-- One common off-axis subsequence of the potential vorticity of the
original velocity. The NS equations hold eventually on each compact time
interval; no original ancient solution is required. -/
theorem exists_unforced_rescaled_subsequence {μ : Measure LiftSpace} [μ.IsAddHaarMeasure]
    {B F U P : Profile}
    (hB : ContDiff ℝ ∞ B) (hF : ContDiff ℝ ∞ F)
    (hU : ContDiff ℝ ∞ U) (hP : ContDiff ℝ ∞ P)
    (ℓ δ c : ℕ → ℝ) (hδ0 : ∀ n, δ n ≠ 0) (T : ℝ)
    (hNS : ∀ a < T, ∀ᶠ n in atTop, ∀ t ∈ Icc a T, ∀ x,
      spatialDivergence (velocity B F U) (ℓ n ^ 2 * t) x = 0 ∧
      navierStokesResidual (velocity B F U) (pressure P) (ℓ n ^ 2 * t) x = 0) :
    let Bs := fun n => scaledProfile (ℓ n) (δ n) (c n) (ℓ n ^ 2) B
    let Fs := fun n => scaledProfile (ℓ n) (δ n) (c n) (ℓ n ^ 2 * δ n) F
    let Us := fun n => scaledProfile (ℓ n) (δ n) (c n) (ℓ n * δ n) U
    let Qs := fun n => scaledProfile (ℓ n) (δ n) (c n) (ℓ n ^ 3 * δ n) (potentialVorticity B U)
    (∀ p : AncientDomain T, ∃ ρ > 0, ∃ M L D A S Lq : ℝ≥0,
      (∀ n, δ n ^ 2 ≤ A) ∧
      (∀ n t, t ∈ Icc (p.1.1 - 1) T →
        LipschitzOnWith Lq (lift (Qs n) t) (closedBall p.1.2 ρ)) ∧
      (∀ n t, t ∈ Icc (p.1.1 - 1) T → ∀ y ∈ closedBall p.1.2 ρ,
        |lift (Qs n) t y| ≤ M) ∧
      (∀ n t, t ∈ Icc (p.1.1 - 1) T → ∀ y ∈ closedBall p.1.2 ρ,
        ‖drift (Bs n) (Us n) t y‖ ≤ L) ∧
      (∀ n t, t ∈ Icc (p.1.1 - 1) T → ∀ y ∈ closedBall p.1.2 ρ,
        |liftedDivergence (Bs n) (Us n) t y| ≤ D) ∧
      (∀ n t, t ∈ Icc (p.1.1 - 1) T → ∀ y ∈ closedBall p.1.2 ρ,
        |(lift (Fs n) t y) ^ 2| ≤ S)) →
    ∃ q : C(AncientDomain T, ℝ), ∃ σ : ℕ → ℕ, StrictMono σ ∧
      ∀ K, IsCompact K →
        TendstoUniformlyOn (fun n p => lift (Qs (σ n)) p.1.1 p.1.2) q atTop K := by
  dsimp only
  intro hlocal
  have hQ : ContDiff ℝ ∞ (potentialVorticity B U) :=
    (directional_smooth hB (0, (0, 1))).neg.sub (directional_smooth hU (0, (1, 0)))
  apply exists_lifted_subsequence (μ := μ) (δ := δ) T
    (fun n => scaledProfile_smooth hB (ℓ n) (δ n) (c n) (ℓ n ^ 2))
    (fun n => scaledProfile_smooth hF (ℓ n) (δ n) (c n) (ℓ n ^ 2 * δ n))
    (fun n => scaledProfile_smooth hU (ℓ n) (δ n) (c n) (ℓ n * δ n))
    (fun n => scaledProfile_smooth hQ (ℓ n) (δ n) (c n) (ℓ n ^ 3 * δ n))
  intro p
  obtain ⟨ρ, hρ, M, L, D, A, S, Lq, hδ, hlip, hq, hb, hd, hH⟩ := hlocal p
  let R : ℕ → Profile := fun n => anisotropicResidual (δ n)
    (scaledProfile (ℓ n) (δ n) (c n) (ℓ n ^ 2) B)
    (scaledProfile (ℓ n) (δ n) (c n) (ℓ n ^ 2 * δ n) F)
    (scaledProfile (ℓ n) (δ n) (c n) (ℓ n * δ n) U)
    (scaledProfile (ℓ n) (δ n) (c n) (ℓ n ^ 3 * δ n) (potentialVorticity B U))
  have hR : ∀ n, ContDiff ℝ ∞ (R n) := fun n => residual_smooth
    (scaledProfile_smooth hB _ _ _ _) (scaledProfile_smooth hF _ _ _ _)
    (scaledProfile_smooth hU _ _ _ _) (scaledProfile_smooth hQ _ _ _ _) _
  have hz : ∀ᶠ n in atTop, ∀ z ∈ Icc (p.1.1 - 1) T ×ˢ closedBall p.1.2 ρ,
      lift (R n) z.1 z.2 = 0 := by
    filter_upwards [hNS (p.1.1 - 1) (by linarith [p.2.1])] with n hn
    intro z hz
    exact rescaled_unforced_equation hB hF hU hP (ℓ n) (δ n) (c n) z.1
      (radialEnergy z.2.1) z.2.2 (hδ0 n) (div_nonneg (sq_nonneg _) (by norm_num))
      (fun x => (hn z.1 hz.1 x).1) (fun x => (hn z.1 hz.1 x).2)
  obtain ⟨G, hG⟩ := bound_of_eventually_zero
    (isCompact_Icc.prod (isCompact_closedBall p.1.2 ρ))
    (fun n => (lift_smooth (hR n)).continuous.continuousOn) hz
  exact ⟨ρ, hρ, M, L, D, A, S, G, Lq, hδ, hlip, hq, hb, hd, hH,
    fun n t ht y hy => hG n (t, y) ⟨ht, hy⟩⟩

end Mettapedia.FluidDynamics.NavierStokes.CIVRescaledCompactness
