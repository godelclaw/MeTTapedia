import MettapediaNS.CIVActualLiftBounds
import MettapediaNS.CIVRawScalarAxisLimit
import MettapediaNS.CIVHilbertCoordinates

/-!
# Remote-past decay of the same actual scalar limit

The original mean geometry supplies a spatially uniform coefficient
price. Singleton compact convergence passes that price to the same
extracted scalar without a new subsequence. Its negative time powers
decay in the remote past. Axis values are handled by the zero extension,
rather than an unproved continuity assertion on the spatial axis.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section

namespace Mettapedia.FluidDynamics.NavierStokes.CIVActualScalarDecay

open Set Filter Function MeasureTheory
open _root_.NavierStokes.AxisymmetricFields (Profile)
open CIVPotentialLift CIVCirculation CIVCirculationComparison CIVRawScalarSources
open CIVActualLiftBounds CIVScalarCompactness CIVHilbertCoordinates
open CIVScalarAxisLimit (zeroExtension)
open scoped Topology

/-- Every power in the actual coefficient price decays under the
stated CIV anisotropy range. No spatial radius enters the limit. -/
theorem coefficientBound_tendsto_zero (C : ℝ) {h : ℝ} (hh : 0 < h) (hhhalf : h < 1 / 2) :
    Tendsto (coefficientBound C h) atTop (𝓝 0) := by
  have h₁ := tendsto_rpow_neg_atTop (show 0 < 3 / 2 - h by linarith)
  have h₂ := tendsto_rpow_neg_atTop (show 0 < 3 / 2 + h by linarith)
  have h₃ := tendsto_rpow_neg_atTop (show 0 < (1 / 2 : ℝ) by norm_num)
  have h₄ := tendsto_rpow_neg_atTop (show 0 < 1 / 2 + h by linarith)
  have h₅ := tendsto_rpow_neg_atTop (show 0 < (1 : ℝ) by norm_num)
  unfold coefficientBound
  simpa only [mul_zero, zero_add] using
    (((((h₁.add h₂).const_mul C).add (h₃.const_mul C)).add (h₄.const_mul C)).add
      ((h₅.const_mul C).const_mul 2))

/-- Point-dependent finite prefixes disappear before taking this
spatially uniform bound. The scalar and subsequence are unchanged. -/
theorem bound_of_compact_limit {T C h : ℝ} (hT : T < 0) {Q : ℕ → Profile}
    {q : C(AncientDomain T, ℝ)} {σ : ℕ → ℕ} (hσ : StrictMono σ)
    (hlim : ∀ S, IsCompact S →
      TendstoUniformlyOn (fun n p => rawLift (Q (σ n)) p.1) q atTop S)
    (hb : ∀ S L b : ℝ, 0 < b → ∀ᶠ n in atTop, ∀ p : ℝ × LiftSpace,
      p.1 ∈ Icc (-S) (-b) → (‖p.2.1‖, p.2.2) ∈ box L →
      |rawLift (Q n) p| ≤ coefficientBound C h b) :
    ∀ p : AncientDomain T, |q p| ≤ coefficientBound C h (-p.1.1) := by
  intro p
  have ht : p.1.1 < 0 := p.2.1.trans_lt hT
  let L := ‖p.1.2.1‖ + |p.1.2.2| + 1
  have hx : (‖p.1.2.1‖, p.1.2.2) ∈ box L := by
    refine ⟨⟨norm_nonneg _, ?_⟩, ?_⟩
    · dsimp only [L]
      linarith [abs_nonneg p.1.2.2]
    · change -L ≤ p.1.2.2 ∧ p.1.2.2 ≤ L
      apply abs_le.mp
      dsimp only [L]
      linarith [norm_nonneg p.1.2.1]
  have hp := (hlim {p} isCompact_singleton).tendsto_at (mem_singleton p)
  have hbound : ∀ᶠ n in atTop,
      |rawLift (Q (σ n)) p.1| ≤ coefficientBound C h (-p.1.1) := by
    filter_upwards [hσ.tendsto_atTop.eventually (hb (-p.1.1) L (-p.1.1) (neg_pos.mpr ht))]
      with n hn
    exact hn p.1 (by simp only [neg_neg, mem_Icc, le_refl, and_self]) hx
  exact le_of_tendsto hp.abs hbound

/-- The genuine zero extension obeys the same price on every spatial
point. The spatial axis contributes zero, without a continuity premise. -/
theorem zeroExtension_bound {T C h : ℝ} (hT : T < 0) (hC : 0 ≤ C)
    {q : C(AncientDomain T, ℝ)}
    (hb : ∀ p : AncientDomain T, |q p| ≤ coefficientBound C h (-p.1.1))
    {t : ℝ} (ht : t ≤ T) (x : LiftSpace) :
    |zeroExtension q (t, x)| ≤ coefficientBound C h (-t) := by
  by_cases hx : x.1 = 0
  · simp only [zeroExtension, hx, ne_eq, not_true_eq_false, and_false, dite_false, abs_zero]
    exact coefficientBound_nonneg hC (neg_pos.mpr (ht.trans_lt hT)) h
  · simpa only [zeroExtension, ht, hx, ne_eq, not_false_eq_true, and_self, dite_true] using
      hb ⟨(t, x), ht, hx⟩

/-- The actual time-dependent coefficient bound supplies the uniform
past-smallness hypothesis of the ancient comparison theorem. -/
theorem uniform_past_smallness {T C h : ℝ} (hT : T < 0) (hC : 0 ≤ C)
    (hh : 0 < h) (hhhalf : h < 1 / 2) {q : C(AncientDomain T, ℝ)}
    (hb : ∀ p : AncientDomain T, |q p| ≤ coefficientBound C h (-p.1.1)) :
    ∀ ε : ℝ, 0 < ε → ∃ c : ℝ,
      ∀ᵐ s ∂volume.restrict (Iio c), ∀ᵐ y ∂spatialMeasure volume,
        |zeroExtension q (s, coordinates.symm y)| ≤ ε := by
  intro ε hε
  have hl : Tendsto (fun s : ℝ => coefficientBound C h (-s)) atBot (𝓝 0) :=
    (coefficientBound_tendsto_zero C hh hhhalf).comp tendsto_neg_atBot_atTop
  obtain ⟨c, hc⟩ := eventually_atBot.mp (hl.eventually (gt_mem_nhds hε))
  let k := min c (T - 1)
  refine ⟨k, ?_⟩
  filter_upwards [ae_restrict_mem measurableSet_Iio] with s hs
  have hsC : s ≤ c := hs.le.trans (min_le_left _ _)
  have hsT : s ≤ T := hs.le.trans ((min_le_right c (T - 1)).trans (by linarith))
  exact Eventually.of_forall fun y =>
    (zeroExtension_bound hT hC hb hsT (coordinates.symm y)).trans (hc s hsC).le

/-- Almost-everywhere ancient vanishing kills this same continuous
off-axis scalar, including its retained upper-time trace. Continuity on
the spatial axis is neither needed nor asserted. -/
theorem eq_zero_of_ae_time {T : ℝ} {q : C(AncientDomain T, ℝ)}
    (hz : ∀ᵐ t ∂volume.restrict (Iio T), ∀ᵐ y ∂spatialMeasure volume,
      zeroExtension q (t, coordinates.symm y) = 0) :
    ∀ p : AncientDomain T, q p = 0 := by
  have hzraw : ∀ᵐ t ∂volume.restrict (Iio T), ∀ᵐ x : LiftSpace, zeroExtension q (t, x) = 0 := by
    filter_upwards [hz] with t ht
    change ∀ᵐ y ∂(volume : Measure LiftSpace).map coordinates.toHomeomorph.toMeasurableEquiv,
      zeroExtension q (t, coordinates.symm y) = 0 at ht
    rw [coordinates.toHomeomorph.toMeasurableEquiv.measurableEmbedding.ae_map_iff] at ht
    filter_upwards [ht] with x hx
    change zeroExtension q (t, coordinates.symm (coordinates x)) = 0 at hx
    simpa only [ContinuousLinearEquiv.symm_apply_apply] using hx
  have hzprod : zeroExtension q =ᵐ[(volume.restrict (Iio T)).prod (volume : Measure LiftSpace)]
      (fun _ => 0) :=
    (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun
      (CIVScalarAxisLimit.measurable_zeroExtension q) measurable_const)).mpr hzraw
  rw [Measure.restrict_prod_eq_prod_univ] at hzprod
  let O : Set (ℝ × LiftSpace) := {p | p.1 < T ∧ p.2.1 ≠ 0}
  have hO : IsOpen O := (isOpen_lt continuous_fst continuous_const).inter
    (isOpen_ne_fun continuous_snd.fst continuous_const)
  have hF : ContinuousOn (zeroExtension q) O := by
    let f : O → AncientDomain T := fun p => ⟨p.1, p.2.1.le, p.2.2⟩
    have hf : Continuous f := continuous_subtype_val.subtype_mk (fun p => ⟨p.2.1.le, p.2.2⟩)
    rw [continuousOn_iff_continuous_domRestrict]
    change Continuous (fun p : O => zeroExtension q p.1)
    have he : (fun p : O => zeroExtension q p.1) = fun p => q (f p) := by
      funext p
      rw [zeroExtension, dite_eq_left (show p.1.1 ≤ T ∧ p.1.2.1 ≠ 0 from ⟨p.2.1.le, p.2.2⟩)]
    rw [he]
    exact q.continuous.comp hf
  have hsub : O ⊆ Iio T ×ˢ univ := fun p hp => ⟨hp.1, mem_univ _⟩
  have hzero := Measure.eqOn_open_of_ae_eq
    (ae_restrict_of_ae_restrict_of_subset hsub hzprod) hO hF continuousOn_const
  have hi (p : AncientDomain T) (ht : p.1.1 < T) : q p = 0 := by
    have he : zeroExtension q p.1 = 0 := hzero ⟨ht, p.2.2⟩
    rw [zeroExtension, dite_eq_left p.2] at he
    exact he
  intro p
  let s : ℕ → AncientDomain T := fun n =>
    ⟨(p.1.1 - 1 / ((n : ℝ) + 1), p.1.2),
      (sub_le_self _ (by positivity)).trans p.2.1, p.2.2⟩
  have hs (n : ℕ) : (s n).1.1 < T :=
    (sub_lt_self _ (by positivity)).trans_le p.2.1
  have hsz (n : ℕ) : q (s n) = 0 := hi (s n) (hs n)
  have hst : Tendsto s atTop (𝓝 p) := by
    apply tendsto_subtype_rng.mpr
    change Tendsto (fun n : ℕ => (p.1.1 - 1 / ((n : ℝ) + 1), p.1.2))
      atTop (𝓝 (p.1.1, p.1.2))
    have hc : Tendsto (fun _ : ℕ => p.1.1) atTop (𝓝 p.1.1) := tendsto_const_nhds
    have ht : Tendsto (fun n : ℕ => p.1.1 - 1 / ((n : ℝ) + 1)) atTop (𝓝 p.1.1) := by
      simpa only [sub_zero] using hc.sub tendsto_one_div_add_atTop_nhds_zero_nat
    exact ht.prodMk_nhds (tendsto_const_nhds :
      Tendsto (fun _ : ℕ => p.1.2) atTop (𝓝 p.1.2))
  have ht := q.continuous.continuousAt.tendsto.comp hst
  change Tendsto (fun n => q (s n)) atTop (𝓝 (q p)) at ht
  rw [show (fun n => q (s n)) = (fun _ => 0) from funext hsz] at ht
  exact tendsto_nhds_unique ht tendsto_const_nhds

end Mettapedia.FluidDynamics.NavierStokes.CIVActualScalarDecay
