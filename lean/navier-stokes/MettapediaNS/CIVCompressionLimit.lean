import MettapediaNS.CIVFiniteRadiusRigidity
import MettapediaNS.CIVActualComparison

/-!
# Compression depletion from the same vanishing scalar subsequence

Every auxiliary radius and axial interval is fixed before taking the
source limit. The derivative bound is uniform on each finite tube and
uses the actual prelimit curl and divergence, not a pointwise upgrade of
weak derivative convergence. No new velocity limit is extracted.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section

namespace Mettapedia.FluidDynamics.NavierStokes.CIVCompressionLimit

open Set Filter Function Metric
open _root_.NavierStokes.AxisymmetricFields (Profile ProfilePoint)
open CIVCirculation CIVComponentRescaling CIVPartialDiffusion CIVRawPotentialVorticity
open CIVPotentialLift CIVRawScalarSources CIVScalarCompactness CIVActualMeridianMomentum
open CIVFiniteRadiusRigidity
open scoped Topology ContDiff

private theorem exists_small_positive (A : ℝ) {b ε : ℝ} (hb : 0 < b) (hε : 0 < ε) :
    ∃ x : ℝ, 0 < x ∧ x < b ∧ A * x < ε := by
  have hc : Continuous (fun x : ℝ => A * x) := by fun_prop
  have hl : Tendsto (fun x : ℝ => A * x) (𝓝 0) (𝓝 0) := by
    simpa only [mul_zero] using hc.tendsto 0
  have hs : ∀ᶠ x in 𝓝[>] (0 : ℝ), x < b ∧ A * x < ε :=
    ((eventually_lt_nhds hb).filter_mono nhdsWithin_le_nhds).and
      ((hl.mono_left nhdsWithin_le_nhds).eventually (gt_mem_nhds hε))
  have hpos : ∀ᶠ x in 𝓝[>] (0 : ℝ), x ∈ Ioi 0 := self_mem_nhdsWithin
  exact (hpos.and hs).exists

/-- A genuine compact rectangle of the same lifted scalar limit
supplies the uniform prelimit scalar price, including the retained time. -/
theorem eventually_scalar_rectangle_bound {T : ℝ} {Q : ℕ → Profile}
    {q : C(AncientDomain T, ℝ)} {σ : ℕ → ℕ}
    (hlim : ∀ S, IsCompact S → TendstoUniformlyOn
      (fun n p => rawLift (Q (σ n)) p.1) q atTop S)
    (hz : ∀ p : AncientDomain T, q p = 0)
    {ρ L Z η ε : ℝ} (hρ : 0 < ρ) (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ R ∈ Icc ρ L, ∀ z ∈ Icc Z (Z + η),
      |Q (σ n) (T, (R, z))| ≤ ε := by
  let D := Icc ρ L ×ˢ Icc Z (Z + η)
  let e := EuclideanSpace.basisFun (Fin 4) ℝ 0
  have hnorm (x : D) : ‖x.1.1 • e‖ = x.1.1 := by
    simp [e, norm_smul, EuclideanSpace.basisFun_apply, PiLp.norm_single,
      abs_of_pos (hρ.trans_le x.2.1.1)]
  let f : D → AncientDomain T := fun x =>
    ⟨(T, (x.1.1 • e, x.1.2)), le_rfl, by
      have hp : 0 < ‖x.1.1 • e‖ := by rw [hnorm x]; exact hρ.trans_le x.2.1.1
      exact norm_pos_iff.mp hp⟩
  have hf : Continuous f := by
    apply Continuous.subtype_mk
    exact continuous_const.prodMk
      ((continuous_subtype_val.fst.smul continuous_const).prodMk continuous_subtype_val.snd)
  let : CompactSpace D := isCompact_iff_compactSpace.mp (isCompact_Icc.prod isCompact_Icc)
  have hs := Metric.tendstoUniformlyOn_iff.mp (hlim (range f) (isCompact_range hf)) ε hε
  filter_upwards [hs] with n hn R hR z hzR
  let x : D := ⟨(R, z), hR, hzR⟩
  have hp := hn (f x) (mem_range_self x)
  rw [hz (f x)] at hp
  change dist 0 (Q (σ n) (T, (‖x.1.1 • e‖, x.1.2))) < ε at hp
  rw [hnorm x] at hp
  simpa only [Real.dist_eq, zero_sub, abs_neg] using hp.le

/-- The finite-radius estimate, source scalar convergence and original
uniform C2 price force actual prelimit axial compression to vanish on
every fixed finite radius interval. Auxiliary boxes precede the limit. -/
theorem compression_tendsto_uniformly_zero {V W : ℕ → Profile} {δ : ℕ → ℝ} {t K : ℝ}
    (hV : ∀ n, ContDiff ℝ ∞ (V n)) (hW : ∀ n, ContDiff ℝ ∞ (W n))
    (hδ : Tendsto δ atTop (𝓝 0)) (hK : 0 ≤ K)
    (hjet : ∀ L η : ℝ, 0 < L → 0 < η → ∀ᶠ n in atTop,
      ∀ R ∈ Icc 0 L, ∀ z ∈ Icc 0 η,
        |V n (t, (R, z))| ≤ K ∧ |directional (spaceDirection 0) (W n) (t, (R, z))| ≤ K ∧
        |directional (spaceDirection 1) (V n) (t, (R, z))| ≤ K ∧
        |directional (spaceDirection 1) (directional (spaceDirection 1) (W n)) (t, (R, z))| ≤ K)
    (hdiv : ∀ L : ℝ, 0 < L → ∀ᶠ n in atTop,
      ∀ R ∈ Ioo 0 L, meridianDivergence (V n) (W n) (t, (R, 0)) = 0)
    (hq : ∀ ρ L η ε : ℝ, 0 < ρ → 0 < ε → ∀ᶠ n in atTop,
      ∀ R ∈ Icc ρ L, ∀ z ∈ Icc 0 η, |scalar (δ n) (V n) (W n) (t, (R, z))| ≤ ε) :
    ∀ L₀ : ℝ, 0 < L₀ → TendstoUniformlyOn
      (fun n R => directional (spaceDirection 1) (W n) (t, (R, 0))) (fun _ => 0)
      atTop (Icc 0 L₀) := by
  intro L₀ hL₀
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  have hquarter : 0 < ε / 4 := by positivity
  have hLlim : Tendsto (fun L : ℝ => 2 * K / L) atTop (𝓝 0) :=
    tendsto_id.const_div_atTop (2 * K)
  obtain ⟨L, hLp, hLL, hcostL⟩ := ((eventually_gt_atTop (0 : ℝ)).and
    ((eventually_ge_atTop L₀).and (hLlim.eventually (gt_mem_nhds hquarter)))).exists
  obtain ⟨η, hη, _hη1, hcostη⟩ := exists_small_positive (6 * K) zero_lt_one hquarter
  obtain ⟨ρ, hρ, hρL, hcostρ⟩ := exists_small_positive (6 * K / η) hLp hquarter
  obtain ⟨Q, hQ, _hQ1, hcostQ⟩ := exists_small_positive (6 * L ^ 2 / η) zero_lt_one hquarter
  let price := fun d : ℝ =>
    2 * K / L + 3 * (2 * (K * ρ + (d ^ 2 * K + L * Q) * L) / η + 2 * K * η)
  have hp0 : price 0 < ε := by
    have he : price 0 = 2 * K / L + (6 * K / η) * ρ +
        (6 * L ^ 2 / η) * Q + 6 * K * η := by dsimp [price]; ring
    rw [he]
    linarith
  have hpcont : ContinuousAt price 0 := by dsimp [price]; fun_prop
  have hp := (hpcont.tendsto.comp hδ).eventually (gt_mem_nhds hp0)
  filter_upwards [hjet L η hLp hη, hdiv L hLp, hq ρ L η Q hρ hQ, hp]
    with n hjn hdn hqn hpn R hR
  have hb := finite_radius_compression_bound (hV n) (hW n) hLp hρ hρL.le hη hK hQ.le
    (by simpa only [zero_add] using hjn)
    (by simpa only [zero_add] using hqn) hdn R ⟨hR.1, hR.2.trans hLL⟩
  simpa only [Real.dist_eq, zero_sub, abs_neg] using hb.trans_lt hpn

end Mettapedia.FluidDynamics.NavierStokes.CIVCompressionLimit
