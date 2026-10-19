import MettapediaNS.CIVRecedingFiniteRigidity
import MettapediaNS.CIVCompressionLimit
import MettapediaNS.CIVRecedingScalarCompactness

/-!
# Four meridional quantities from vanishing translated curl

The same smooth prelimit fields retain their curvature correction.
A long radial interval, an axial increment and a curl tolerance are
chosen in that order before taking the source limit. The axial radial-
velocity derivative retains its physical factor delta.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section

namespace Mettapedia.FluidDynamics.NavierStokes.CIVRecedingCompressionLimit

open Set Filter Function Metric
open _root_.NavierStokes.AxisymmetricFields (Profile ProfilePoint)
open CIVCirculation CIVComponentRescaling CIVPartialDiffusion CIVRawPotentialVorticity
open CIVRecedingGeometry CIVRecedingScalarCompactness CIVRecedingFiniteRigidity
open scoped Topology ContDiff

/-- The four physical meridional observers in the translated plane. -/
def meridionalSize (V W : Profile) (δ a : ℝ) (p : ProfilePoint) : ℝ :=
  |directional (spaceDirection 1) W p| + |V p / (p.2.1 + a)| +
    |directional (spaceDirection 0) V p| + |δ * directional (spaceDirection 1) V p|

theorem meridionalSize_nonneg (V W : Profile) (δ a : ℝ) (p : ProfilePoint) :
    0 ≤ meridionalSize V W δ a p := by unfold meridionalSize; positivity

/-- Compact convergence includes every fixed spatial box at the retained
upper time. No off-axis restriction or changing observation set is used. -/
theorem eventually_scalar_window_bound {T : ℝ} {Q : ℕ → Profile}
    (hlim : ∀ S : Set (AncientDomain T), IsCompact S → TendstoUniformlyOn
      (fun n p => Q n p.1) (fun _ => 0) atTop S)
    (L : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ x ∈ window L, |Q n (T, x)| ≤ ε := by
  let D := window L
  let f : D → AncientDomain T := fun x => ⟨(T, x.1), le_rfl⟩
  have hf : Continuous f := Continuous.subtype_mk
    (continuous_const.prodMk continuous_subtype_val) _
  let : CompactSpace D := isCompact_iff_compactSpace.mp (isCompact_Icc.prod isCompact_Icc)
  have hs := Metric.tendstoUniformlyOn_iff.mp (hlim (range f) (isCompact_range hf)) ε hε
  filter_upwards [hs] with n hn x hx
  have hp := hn (f ⟨x, hx⟩) (mem_range_self _)
  simpa only [Real.dist_eq, zero_sub, abs_neg] using hp.le

/-- Actual C2 bounds and incompressibility convert vanishing curl on
fixed boxes into all four meridional observers. Bounded velocities at a
mean-value point replace any additional velocity compactness argument. -/
theorem meridionalSize_tendsto_uniformly_zero {V W : ℕ → Profile}
    {δ a : ℕ → ℝ} {t K : ℝ}
    (hV : ∀ n, ContDiff ℝ ∞ (V n)) (hW : ∀ n, ContDiff ℝ ∞ (W n))
    (hδ : Tendsto δ atTop (𝓝 0)) (ha : Tendsto a atTop atTop) (hK : 0 ≤ K)
    (hjet : ∀ L : ℝ, 0 < L → ∀ᶠ n in atTop, ∀ x ∈ window L,
      |V n (t, x)| ≤ K ∧ |directional (spaceDirection 1) (V n) (t, x)| ≤ K ∧
      |directional (spaceDirection 1) (directional (spaceDirection 1) (W n)) (t, x)| ≤ K)
    (hdiv : ∀ L : ℝ, 0 < L → ∀ᶠ n in atTop, ∀ x ∈ window L,
      directional (spaceDirection 0) (V n) (t, x) +
        directional (spaceDirection 1) (W n) (t, x) = -V n (t, x) / (x.1 + a n))
    (hq : ∀ L ε : ℝ, 0 < L → 0 < ε → ∀ᶠ n in atTop, ∀ x ∈ window L,
      |numerator (δ n) (V n) (W n) (t, x)| ≤ ε) :
    ∀ L₀ : ℝ, 0 < L₀ → TendstoUniformlyOn
      (fun n x => meridionalSize (V n) (W n) (δ n) (a n) (t, x))
      (fun _ => 0) atTop (window L₀) := by
  intro L₀ hL₀
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  have hquarter : 0 < ε / 4 := by positivity
  have hRlim : Tendsto (fun R : ℝ => 2 * K / R) atTop (𝓝 0) :=
    tendsto_id.const_div_atTop (2 * K)
  obtain ⟨R, hR, hRL, hcostR⟩ := ((eventually_gt_atTop (0 : ℝ)).and
    ((eventually_ge_atTop L₀).and (hRlim.eventually (gt_mem_nhds hquarter)))).exists
  obtain ⟨η, hη, _hη1, hcostη⟩ :=
    CIVCompressionLimit.exists_small_positive (4 * K) zero_lt_one hquarter
  obtain ⟨Q, hQ, _hQ1, hcostQ⟩ :=
    CIVCompressionLimit.exists_small_positive (8 * R / η) zero_lt_one hquarter
  let price : ℝ × ℝ → ℝ := fun p =>
    2 * K / R + 4 * K * p.2 + 8 * R * (p.1 ^ 2 * K + Q) / η +
      4 * K * η + |p.1| * K
  have hp0 : price (0, 0) < ε := by
    have he : price (0, 0) = 2 * K / R + (8 * R / η) * Q + 4 * K * η := by
      dsimp [price]; ring
    rw [he]
    linarith only [hcostR, hcostη, hcostQ, hε]
  have hpcont : ContinuousAt price (0, 0) := by dsimp [price]; fun_prop
  have hinv : Tendsto (fun n => 1 / (a n - R)) atTop (𝓝 0) :=
    (show Tendsto (fun n => a n - R) atTop atTop by
      simpa only [sub_eq_add_neg] using
        tendsto_atTop_add_const_right atTop (-R) ha).const_div_atTop 1
  have hp := (hpcont.tendsto.comp (hδ.prodMk_nhds hinv)).eventually (gt_mem_nhds hp0)
  let L := R + L₀ + η
  have hL : 0 < L := by dsimp [L]; positivity
  filter_upwards [hjet L hL, hdiv L hL, hq L Q hL hQ,
    ha.eventually (eventually_gt_atTop R), hp] with n hjn hdn hqn han hpn x hx
  have hgap : 0 < a n - R := sub_pos.mpr han
  have hrect (r : ℝ) (hr : r ∈ Icc (-R) R) (z : ℝ) (hz : z ∈ Icc x.2 (x.2 + η)) :
      (r, z) ∈ window L := by
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> dsimp [L] <;>
      linarith [hr.1, hr.2, hz.1, hz.2, hx.2.1, hx.2.2]
  have hxR : x.1 ∈ Icc (-R) R := ⟨by linarith [hx.1.1], by linarith [hx.1.2]⟩
  have hxL := hrect x.1 hxR x.2 ⟨le_rfl, by linarith⟩
  let H := (δ n) ^ 2 * K + Q
  have hH : 0 ≤ H := by dsimp [H]; positivity
  have hwr (y : Plane) (hy : y ∈ window L) :
      |directional (spaceDirection 0) (W n) (t, y)| ≤ H := by
    have he : directional (spaceDirection 0) (W n) (t, y) =
        (δ n) ^ 2 * directional (spaceDirection 1) (V n) (t, y) -
          numerator (δ n) (V n) (W n) (t, y) := by unfold numerator; ring
    rw [he]
    apply (abs_sub _ _).trans
    rw [abs_mul, abs_of_nonneg (sq_nonneg _)]
    exact add_le_add (mul_le_mul_of_nonneg_left (hjn y hy).2.1 (sq_nonneg _)) (hqn y hy)
  have hcomp := finite_receding_compression_bound (hV n) (hW n) hR hη hK hH hgap
    (fun r hr z hz => ⟨(hjn _ (hrect r hr z hz)).1,
      hwr _ (hrect r hr z hz), (hjn _ (hrect r hr z hz)).2.2⟩)
    (fun r hr => hdn (r, x.2) (hrect r ⟨hr.1.le, hr.2.le⟩ _ ⟨le_rfl, by linarith⟩))
    x.1 hxR
  change |directional (spaceDirection 1) (W n) (t, x)| ≤
    K / R + K / (a n - R) + (4 * R * H / η + 2 * K * η) at hcomp
  have hcurv : |V n (t, x) / (x.1 + a n)| ≤ K / (a n - R) := by
    have hxpos : 0 < x.1 + a n := by linarith [hxR.1]
    rw [abs_div, abs_of_pos hxpos]
    exact (div_le_div_of_nonneg_right (hjn x hxL).1 hxpos.le).trans
      (div_le_div_of_nonneg_left hK hgap (by linarith [hxR.1]))
  have hrad : |directional (spaceDirection 0) (V n) (t, x)| ≤
      |directional (spaceDirection 1) (W n) (t, x)| + K / (a n - R) := by
    have he : directional (spaceDirection 0) (V n) (t, x) =
        -directional (spaceDirection 1) (W n) (t, x) - V n (t, x) / (x.1 + a n) := by
      have hh := hdn x hxL
      rw [neg_div] at hh
      linarith only [hh]
    rw [he]
    exact (abs_sub _ _).trans (by rw [abs_neg]; exact add_le_add le_rfl hcurv)
  have hlast : |δ n * directional (spaceDirection 1) (V n) (t, x)| ≤ |δ n| * K := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hjn x hxL).2.1 (abs_nonneg _)
  have hbound : meridionalSize (V n) (W n) (δ n) (a n) (t, x) ≤
      price (δ n, 1 / (a n - R)) := by
    unfold meridionalSize
    dsimp only [Prod.fst, Prod.snd]
    have hh := add_le_add (add_le_add (add_le_add hcomp hcurv)
      (hrad.trans (add_le_add hcomp le_rfl))) hlast
    exact hh.trans_eq (by dsimp [price, H]; ring)
  simpa only [Real.dist_eq, zero_sub, abs_neg,
    abs_of_nonneg (meridionalSize_nonneg _ _ _ _ _)] using hbound.trans_lt hpn

end Mettapedia.FluidDynamics.NavierStokes.CIVRecedingCompressionLimit
