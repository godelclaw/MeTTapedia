import MettapediaNS.CIVRawDerivativeWeak

/-!
# Common weak limits of the actual derivative observations

All 25 measurable derivative observations are extracted on one refinement
of a supplied subsequence, simultaneously over countably many compact
regions. A fixed-representative compact price controls the finite early
prefix without an axis-continuity hypothesis. The limits retain the sharp
eventual bounds and are glued using their agreement on overlaps.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section

namespace Mettapedia.FluidDynamics.NavierStokes.CIVRawDerivativeCompactness

open Set Filter Function MeasureTheory
open _root_.NavierStokes.AxisymmetricFields (Profile)
open CIVPotentialLift CIVRawDerivativeObservations CIVWeakFieldLimit
open CIVDriftCompactness (Coordinate)
open scoped Topology ContDiff NNReal

/-- The finite early prefix is controlled by genuine compact bounds for
each representative, rather than continuity of its derivative observations
on the axis. One bound works for all 25 entries. -/
theorem exists_uniform_bound_of_eventual {B W : ℕ → Profile}
    (hB : ∀ n, ContDiff ℝ ∞ (B n)) (hW : ∀ n, ContDiff ℝ ∞ (W n))
    {K : Set (ℝ × LiftSpace)} (hK : IsCompact K) (C : ℝ≥0)
    (hb : ∀ᶠ n in atTop, ∀ p ∈ K, ∀ i j, |observation (B n) (W n) i j p| ≤ C) :
    ∃ D : ℝ≥0, ∀ n p, p ∈ K → ∀ i j, |observation (B n) (W n) i j p| ≤ D := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 hb
  choose A hA using fun n : Fin N => exists_compact_bound (hB n) (hW n) hK
  let S : ℝ≥0 := ∑ n : Fin N, A n
  refine ⟨C + S, ?_⟩
  intro n p hp i j
  by_cases hn : N ≤ n
  · exact (hN n hn p hp i j).trans (le_add_of_nonneg_right S.coe_nonneg)
  · let k : Fin N := ⟨n, lt_of_not_ge hn⟩
    have hk : A k ≤ S := Finset.single_le_sum (fun _ _ => bot_le) (Finset.mem_univ k)
    calc
      |observation (B n) (W n) i j p| ≤ A k := hA k p hp i j
      _ ≤ S := by exact_mod_cast hk
      _ ≤ C + S := le_add_of_nonneg_left C.coe_nonneg

/-- All derivative entries on all compact regions use one refinement.
The glued fields have the sharp original eventual bounds, not the larger
finite-prefix constants. -/
theorem exists_subsequence_eventual {B W : ℕ → Profile}
    (hB : ∀ n, ContDiff ℝ ∞ (B n)) (hW : ∀ n, ContDiff ℝ ∞ (W n))
    (K : ℕ → Set (ℝ × LiftSpace)) (hK : ∀ k, IsCompact (K k)) (C : ℕ → ℝ≥0)
    (hb : ∀ k, ∀ᶠ n in atTop, ∀ p ∈ K k, ∀ i j,
      |observation (B n) (W n) i j p| ≤ C k)
    (τ : ℕ → ℕ) (hτ : StrictMono τ) :
    ∃ g : Coordinate → Coordinate → (ℝ × LiftSpace) → ℝ,
      ∃ σ : ℕ → ℕ, StrictMono σ ∧
      (∀ i j, Measurable (g i j)) ∧
      (∀ k i j, MemLp (g i j) 2 (volume.restrict (K k))) ∧
      (∀ k i j, ∀ᵐ p ∂volume.restrict (K k), |g i j p| ≤ C k) ∧
      ∀ k i j w, MemLp w 2 (volume.restrict (K k)) →
        Tendsto (fun n => ∫ p in K k, observation (B (τ (σ n))) (W (τ (σ n))) i j p * w p)
          atTop (𝓝 (∫ p in K k, g i j p * w p)) := by
  choose D hD using fun k => exists_uniform_bound_of_eventual hB hW (hK k) (C k) (hb k)
  let μ (i : ℕ × (Coordinate × Coordinate)) : Measure (ℝ × LiftSpace) := volume.restrict (K i.1)
  let : ∀ i : ℕ × (Coordinate × Coordinate), IsFiniteMeasure (μ i) :=
    fun i => isFiniteMeasure_restrict.mpr (hK i.1).measure_lt_top.ne
  let (i : ℕ × (Coordinate × Coordinate)) : IsSeparable (μ i) := inferInstance
  have hm (i : ℕ × (Coordinate × Coordinate)) (n : ℕ) :
      AEStronglyMeasurable (observation (B (τ n)) (W (τ n)) i.2.1 i.2.2) (μ i) :=
    (observation_measurable _ _ _ _).aestronglyMeasurable
  have hbound (i : ℕ × (Coordinate × Coordinate)) (n : ℕ) :
      ∀ᵐ p ∂μ i, |observation (B (τ n)) (W (τ n)) i.2.1 i.2.2 p| ≤ D i.1 := by
    filter_upwards [ae_restrict_mem (hK i.1).measurableSet] with p hp
    exact hD i.1 (τ n) p hp i.2.1 i.2.2
  obtain ⟨u, σ, hσ, hu, _, hw⟩ := exists_common_bounded_subsequence μ
    (fun i n => observation (B (τ n)) (W (τ n)) i.2.1 i.2.2)
    (fun i => D i.1) hm hbound
  have hub (k : ℕ) (i j : Coordinate) :
      ∀ᵐ p ∂volume.restrict (K k), |u (k, (i, j)) p| ≤ C k := by
    let : IsFiniteMeasure (volume.restrict (K k)) :=
      isFiniteMeasure_restrict.mpr (hK k).measure_lt_top.ne
    apply ae_abs_le_of_eventual_weak_L2 (C k)
      (fun n => MemLp.of_bound (hm (k, (i, j)) (σ n)) (D k)
        (by simpa only [Real.norm_eq_abs] using hbound (k, (i, j)) (σ n)))
      (hu (k, (i, j))) ?_ (hw (k, (i, j)))
    filter_upwards [(hτ.comp hσ).tendsto_atTop.eventually (hb k)] with n hn
    filter_upwards [ae_restrict_mem (hK k).measurableSet] with p hp
    exact hn p hp i j
  have hcompat (i j : Coordinate) (k l : ℕ) :
      u (k, (i, j)) =ᵐ[volume.restrict (K k ∩ K l)] u (l, (i, j)) := by
    let : IsFiniteMeasure (volume.restrict (K k)) :=
      isFiniteMeasure_restrict.mpr (hK k).measure_lt_top.ne
    let : IsFiniteMeasure (volume.restrict (K l)) :=
      isFiniteMeasure_restrict.mpr (hK l).measure_lt_top.ne
    exact ae_eq_on_overlap (hK k).measurableSet (hK l).measurableSet
      (hu (k, (i, j))) (hu (l, (i, j))) (hw (k, (i, j))) (hw (l, (i, j)))
  choose g hgm hge using fun ij : Coordinate × Coordinate => exists_measurable_gluing K
    (fun k => (hK k).measurableSet) (fun k => u (k, ij))
    (fun k => (hu (k, ij)).aestronglyMeasurable) (hcompat ij.1 ij.2)
  refine ⟨fun i j => g (i, j), σ, hσ, (fun i j => hgm (i, j)), ?_, ?_, ?_⟩
  · exact fun k i j => (memLp_congr_ae (hge (i, j) k)).mpr (hu (k, (i, j)))
  · intro k i j
    filter_upwards [hge (i, j) k, hub k i j] with p hp hp'
    rwa [hp]
  · intro k i j w hwm
    have he : (∫ p in K k, g (i, j) p * w p) = ∫ p in K k, u (k, (i, j)) p * w p := by
      apply integral_congr_ae
      filter_upwards [hge (i, j) k] with p hp
      rw [hp]
    rw [he]
    exact hw (k, (i, j)) w hwm

end Mettapedia.FluidDynamics.NavierStokes.CIVRawDerivativeCompactness
