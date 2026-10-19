import MettapediaNS.CIVRawCirculationRescaling

/-!
# Vanishing circulation of the same actual mean fields

The inherited component bounds and actual mean momentum equation supply
the finite-cylinder comparison. The source is priced only by the actual
Cartesian internal-force amplitude. The mean pressure is constructed
from the same full velocity, and no smooth radial-energy representation
is required. Remote time and the closing barrier are fixed before the
rescaling limit, as in `CIVCirculationLimit`.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section

namespace Mettapedia.FluidDynamics.NavierStokes.CIVActualCirculationLimit

open Set Filter Function MeasureTheory
open _root_.NavierStokes.ProblemStatement
open _root_.NavierStokes.AxisymmetricFields (Profile)
open CIVAngularEquation CIVAngularSmooth CIVPressureGauge CIVComponentRescaling
open CIVActualCirculation CIVRawCirculationRescaling CIVCirculation
open CIVCirculationComparison CIVCirculationBarrier CIVCirculationLimit
open SwirlBudget AveragedSwirl
open scoped Topology ContDiff

/-- Full inherited component bounds and the actual internally forced
mean equation imply circulation decay. The smooth representatives may
depend on the index, and only eventual finite rectangles solve momentum. -/
theorem circulation_tendsto_zero_of_actual_mean {G : ℕ → VelocityField}
    (hG : ∀ n, ContDiff ℝ ∞ (G n)) (ℓ δ c : ℕ → ℝ)
    (hℓ : ∀ n, 0 < ℓ n) (hδ : ∀ n, 0 < δ n) (hδ0 : Tendsto δ atTop (𝓝 0))
    (C h K b : ℝ) (hC : 0 ≤ C) (hh : 0 < h) (hb : 0 < b)
    (hvalues : ∀ T L a : ℝ, 0 < a → ∀ᶠ n in atTop,
      ∀ s ∈ Icc (-T) (-a), ∀ y ∈ box L, ∀ i : Fin 3,
        |scaled (ℓ n) (δ n) (c n) (if i = 0 then ℓ n else ℓ n * δ n)
          (component (meanVelocity (G n)) i) (s, y)| ≤ C * (-s) ^ (-componentWeight h i))
    (hfields : ∀ T L : ℝ, 0 < L → ∀ᶠ n in atTop, ∀ s ∈ Icc (-T) (-b), ∀ y ∈ box L,
      navierStokesResidual (meanVelocity (G n)) (meanPressure (canonicalPressure (G n)))
        ((ℓ n) ^ 2 * s) (physicalSample (ℓ n) (δ n) (c n) y) =
          internalForce (G n) ((ℓ n) ^ 2 * s, physicalSample (ℓ n) (δ n) (c n) y) ∧
      (ℓ n) ^ 3 * ‖internalForce (G n)
        ((ℓ n) ^ 2 * s, physicalSample (ℓ n) (δ n) (c n) y)‖ ≤ K)
    (t : ℝ) (ht : t ≤ -b) (x : Plane) (hx : 0 ≤ x.1) :
    Tendsto (fun n => normalizedCirculation (meanVelocity (G n)) (ℓ n) (δ n) (c n) (t, x))
      atTop (𝓝 0) := by
  let J : ℕ → Profile := fun n => normalizedCirculation (meanVelocity (G n)) (ℓ n) (δ n) (c n)
  let V : ℕ → Profile := fun n => scaled (ℓ n) (δ n) (c n) (ℓ n) (component (meanVelocity (G n)) 0)
  let W : ℕ → Profile := fun n => scaled (ℓ n) (δ n) (c n) (ℓ n * δ n)
    (component (meanVelocity (G n)) 2)
  let MV := C * b ^ (-(1 / 2 : ℝ))
  let MW := C * b ^ (-(1 / 2 + h))
  let Db := MW
  have hDb : 0 ≤ Db := mul_nonneg hC (Real.rpow_nonneg hb.le _)
  have hmean (n : ℕ) : ContDiff ℝ ∞ (meanVelocity (G n)) := meanVelocity_contDiff (hG n)
  have hpressure (n : ℕ) : ContDiff ℝ ∞ (meanPressure (canonicalPressure (G n))) :=
    meanPressure_smooth (canonicalPressure_smooth (hG n))
  have hrot (n : ℕ) (s : ℝ) : AxisymmetricVelocity (meanVelocity (G n)) s := by
    intro θ y
    exact meanVel_rot ((hG n).continuous.comp (continuous_const.prodMk continuous_id)) θ y
  have hpr (n : ℕ) (s : ℝ) : AxisymmetricPressure (meanPressure (canonicalPressure (G n))) s :=
    fun θ y => meanPressure_rot (canonicalPressure_smooth (hG n)).continuous s θ y
  have hp (n : ℕ) (s : ℝ) : Differentiable ℝ
      (fun y => meanPressure (canonicalPressure (G n)) (s, y)) :=
    ((hpressure n).comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp)
  have hJ (n : ℕ) : ContDiff ℝ ∞ (J n) := normalizedCirculation_smooth (hmean n) _ _ _
  apply tendsto_zero_of_eventual_barriers (Cv := C) (k := MV ^ 2 + MW ^ 2 + 4) t x hC
    (fun T hT => initialCoefficient_nonneg hC (by linarith))
    (initialCoefficient_tendsto_zero C hh) (initialCoefficient_sqrt_tendsto_zero C hh)
  intro T hT hTt α hα
  let L := |x.1| + |x.2| + Db / α + 1
  have hdiv : 0 ≤ Db / α := div_nonneg hDb hα.le
  have hL0 : 0 < L := by dsimp [L]; positivity
  have hcover : x ∈ box L := by
    have hR := le_abs_self x.1
    have hZ := abs_le.mp (le_refl |x.2|)
    exact ⟨⟨hx, by dsimp [L]; linarith [abs_nonneg x.2]⟩,
      ⟨by dsimp [L]; linarith [abs_nonneg x.1], by dsimp [L]; linarith [abs_nonneg x.1]⟩⟩
  have hL : Db ≤ α * L := by
    have hd : α * (Db / α) = Db := by field_simp
    dsimp [L]
    nlinarith [mul_nonneg hα.le (abs_nonneg x.1), mul_nonneg hα.le (abs_nonneg x.2)]
  have hδ1 : ∀ᶠ n in atTop, δ n < 1 := hδ0.eventually (gt_mem_nhds (by norm_num))
  have hsmall : ∀ᶠ n in atTop, δ n * K < α := by
    have he : Tendsto (fun n => δ n * K) atTop (𝓝 0) := by simpa using hδ0.mul_const K
    exact he.eventually (gt_mem_nhds hα)
  filter_upwards [hvalues T L T (by linarith), hvalues T L b hb, hfields T L hL0,
    hδ1, hsmall] with n hnI hnB hnF hnδ hnα
  have hδsq : (δ n) ^ 2 ≤ 1 := by nlinarith [hδ n]
  have hV (s : ℝ) (hs : s ∈ Icc (-T) (-b)) (y : Plane) (hy : y ∈ box L) :
      |V n (s, y)| ≤ C * (-s) ^ (-(1 / 2 : ℝ)) := by
    simpa [V, componentWeight] using hnB s hs y hy 0
  have hS (s : ℝ) (hs : s ∈ Icc (-T) (-b)) (y : Plane) (hy : y ∈ box L) :
      |scaled (ℓ n) (δ n) (c n) (ℓ n * δ n) (component (meanVelocity (G n)) 1) (s, y)| ≤ MW := by
    have hhS : |scaled (ℓ n) (δ n) (c n) (ℓ n * δ n)
        (component (meanVelocity (G n)) 1) (s, y)| ≤ C * (-s) ^ (-(1 / 2 + h)) := by
      simpa [componentWeight] using hnB s hs y hy 1
    exact hhS.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos hb (by linarith [hs.2]) (by linarith)) hC)
  have hinitial : ∀ y ∈ box L, |J n (-T, y)| ≤ initialCoefficient C h T * y.1 := by
    intro y hy
    have hhS : |scaled (ℓ n) (δ n) (c n) (ℓ n * δ n)
        (component (meanVelocity (G n)) 1) (-T, y)| ≤ C * T ^ (-(1 / 2 + h)) := by
      simpa [componentWeight] using hnI (-T) ⟨le_rfl, le_rfl⟩ y hy 1
    change |normalizedCirculation _ _ _ _ (-T, y)| ≤ _
    rw [normalizedCirculation_eq, abs_mul, abs_of_nonneg hy.1.1]
    exact (mul_le_mul_of_nonneg_left hhS hy.1.1).trans_eq (by dsimp [initialCoefficient]; ring)
  have hgrowth : ∀ s ∈ Icc (-T) (-b), ∀ y ∈ box L, |J n (s, y)| ≤ Db * y.1 := by
    intro s hs y hy
    change |normalizedCirculation _ _ _ _ (s, y)| ≤ _
    rw [normalizedCirculation_eq, abs_mul, abs_of_nonneg hy.1.1]
    exact (mul_le_mul_of_nonneg_left (hS s hs y hy) hy.1.1).trans_eq (mul_comm _ _)
  have hv : ∀ s ∈ Ioc (-T) (-b), ∀ y ∈ innerBox L,
      -C / Real.sqrt (-s) ≤ V n (s, y) ∧ |V n (s, y)| ≤ MV ∧ |W n (s, y)| ≤ MW := by
    intro s hs y hy
    have hs' : s ∈ Icc (-T) (-b) := ⟨hs.1.le, hs.2⟩
    have hy' : y ∈ box L := ⟨⟨hy.1.1.le, hy.1.2.le⟩, ⟨hy.2.1.le, hy.2.2.le⟩⟩
    have hvS := hV s hs' y hy'
    have hvL : -C / Real.sqrt (-s) ≤ V n (s, y) := by
      have hnonneg : 0 ≤ -s := by linarith [hs.2]
      simpa [div_eq_mul_inv, Real.rpow_neg hnonneg, Real.sqrt_eq_rpow] using (abs_le.mp hvS).1
    have hvB : |V n (s, y)| ≤ MV := hvS.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos hb (by linarith [hs.2]) (by norm_num)) hC)
    have hwS : |W n (s, y)| ≤ C * (-s) ^ (-(1 / 2 + h)) := by
      simpa [W, componentWeight] using hnB s hs' y hy' 2
    exact ⟨hvL, hvB, hwS.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos hb (by linarith [hs.2]) (by linarith)) hC)⟩
  have hf : ∀ s ∈ Ioc (-T) (-b), ∀ y ∈ innerBox L,
      |operator (δ n) (V n) (W n) (J n) s y| ≤ α * y.1 := by
    intro s hs y hy
    have hs' : s ∈ Icc (-T) (-b) := ⟨hs.1.le, hs.2⟩
    have hy' : y ∈ box L := ⟨⟨hy.1.1.le, hy.1.2.le⟩, ⟨hy.2.1.le, hy.2.2.le⟩⟩
    change |operator (δ n) (scaled _ _ _ _ _) (scaled _ _ _ _ _)
      (normalizedCirculation _ _ _ _) s y| ≤ _
    rw [operator_normalizedCirculation (hmean n) (hrot n) (hpr n) (hp n)
      (hℓ n).ne' (hδ n).ne' s y hy.1.1.ne' (hnF s hs' y hy').1]
    exact (normalized_torque_bound (hℓ n).le (hδ n).le s y hy.1.1.le (hnF s hs' y hy').2).trans
      (mul_le_mul_of_nonneg_right hnα.le hy.1.1.le)
  have hcomp := abs_le_barrier (J := J n) (V := V n) (W := W n)
    (initialCoefficient C h T) C T α MV MW (δ n) b L Db
    (initialCoefficient_nonneg hC (by linarith)) hC hα.le hb hDb hL hδsq
    (hJ n).continuous.continuousOn
    (fun s _ => ((hJ n).comp (contDiff_const.prodMk contDiff_id)).of_le (by simp))
    (fun s _ y _ => ((hJ n).comp (contDiff_id.prodMk contDiff_const)).differentiable (by simp) s)
    hinitial (fun s _ z _ => normalizedCirculation_axis _ _ _ _ _ _)
    hgrowth hv hf
  exact hcomp t ⟨hTt, ht⟩ x hcover

end Mettapedia.FluidDynamics.NavierStokes.CIVActualCirculationLimit
