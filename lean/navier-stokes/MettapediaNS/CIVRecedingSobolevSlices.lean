import MettapediaNS.CIVRecedingDriftReconstruction
import MettapediaNS.CIVDriftSobolevLimit
import MettapediaNS.CIVRecedingHilbertCoordinates

/-!
# Common Sobolev time slices of the actual receding drift

All four extracted scalar derivative identities hold on one common set
of time slices for every spatial test and direction. Countable compact
exhaustion then reconstructs the weak derivative on the full spatial
plane. The same observations determine the vector, matrix and bounds.
-/

set_option autoImplicit false
noncomputable section

namespace Mettapedia.FluidDynamics.NavierStokes.CIVRecedingSobolevSlices

open Set Filter Function MeasureTheory
open CIVCirculation CIVComponentRescaling CIVPartialDiffusion CIVRecedingDriftCompactness
open CIVRecedingDriftReconstruction
open CIVSobolevRepresentative CIVRecedingHilbertCoordinates
open scoped Topology ContDiff NNReal

theorem spatial_tests_of_joint_limits {I J : Set ℝ} {K : Set Plane}
    (hI : IsOpen I) (hJ : IsCompact J) (hK : IsCompact K) (hIJ : I ⊆ J)
    (v : Observation → (ℝ × Plane) → ℝ)
    (hm : ∀ i, Measurable (v i)) (C : Observation → ℝ≥0)
    (hb : ∀ i, ∀ᵐ p ∂volume.restrict (J ×ˢ K), |v i p| ≤ C i)
    (hw : ∀ i j (Φ : ℝ × Plane → ℝ), ContDiff ℝ ∞ Φ → HasCompactSupport Φ →
      tsupport Φ ⊆ J ×ˢ K →
        (∫ p in J ×ˢ K, v (i, none) p * directional (spaceDirection j) Φ p) =
          -(∫ p in J ×ˢ K, v (i, some j) p * Φ p)) :
    ∀ᵐ t ∂volume.restrict I, ∀ i j (φ : Plane → ℝ),
      ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ K →
        (∫ x in K, v (i, none) (t, x) * directional (basisVector j) φ x) +
          (∫ x in K, v (i, some j) (t, x) * φ x) = 0 := by
  let : (volume : Measure Plane).IsAddHaarMeasure := by
    change Measure.IsAddHaarMeasure ((volume : Measure ℝ).prod (volume : Measure ℝ))
    infer_instance
  let : IsFiniteMeasure ((volume : Measure Plane).restrict K) :=
    isFiniteMeasure_restrict.mpr hK.measure_lt_top.ne
  let : IsSeparable ((volume : Measure Plane).restrict K) := inferInstance
  have hprod : (volume.restrict J).prod ((volume : Measure Plane).restrict K) =
      (volume : Measure (ℝ × Plane)).restrict (J ×ˢ K) :=
    Measure.prod_restrict J K
  apply ae_all_iff.2
  intro i
  apply ae_all_iff.2
  intro j
  apply CIVWeakSliceFields.ae_all_directional_tests_of_spacetime
    (μ := (volume : Measure Plane)) hI hJ hK hIJ
    (hm (i, none)) (hm (i, some j)) (C (i, none)) (C (i, some j))
    ?_ (basisVector j) ?_
  · rw [hprod]
    filter_upwards [hb (i, none), hb (i, some j)] with p h1 h2
    exact ⟨h1, h2⟩
  · intro Φ hΦ hc hΦK
    rw [hprod]
    rw [← spaceDirection_eq_basisVector j]
    exact hw i j Φ hΦ hc (hΦK.trans (Set.prod_mono hIJ Subset.rfl))

theorem ae_weak_vector_identity_of_drift_limit {I J : Set ℝ} {K : Set Plane}
    (hI : IsOpen I) (hJ : IsCompact J) (hK : IsCompact K) (hIJ : I ⊆ J)
    (v : Observation → (ℝ × Plane) → ℝ)
    (hm : ∀ i, Measurable (v i)) (C : Observation → ℝ≥0)
    (hb : ∀ i, ∀ᵐ p ∂volume.restrict (J ×ˢ K), |v i p| ≤ C i)
    (hw : ∀ i j (Φ : ℝ × Plane → ℝ), ContDiff ℝ ∞ Φ → HasCompactSupport Φ →
      tsupport Φ ⊆ J ×ˢ K →
        (∫ p in J ×ˢ K, v (i, none) p * directional (spaceDirection j) Φ p) =
          -(∫ p in J ×ˢ K, v (i, some j) p * Φ p)) :
    ∀ᵐ t ∂volume.restrict I, ∀ w : Plane, ∀ φ : Plane → ℝ,
      ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ K →
        (∫ x in K,
          directional w φ x • vector (fun i => v (i, none) (t, x)) +
            φ x • derivative (fun i j => v (i, some j) (t, x)) w) = 0 := by
  let : (volume : Measure Plane).IsAddHaarMeasure := by
    change Measure.IsAddHaarMeasure ((volume : Measure ℝ).prod (volume : Measure ℝ))
    infer_instance
  let : IsFiniteMeasure ((volume : Measure Plane).restrict K) :=
    isFiniteMeasure_restrict.mpr hK.measure_lt_top.ne
  have hprod : (volume.restrict J).prod ((volume : Measure Plane).restrict K) =
      (volume : Measure (ℝ × Plane)).restrict (J ×ˢ K) := Measure.prod_restrict J K
  have hs (i : Observation) :
      ∀ᵐ t ∂volume.restrict J,
        MemLp (fun x => v i (t, x)) 2 ((volume : Measure Plane).restrict K) := by
    apply CIVWeakSliceFields.slices_memLp_of_bound (hm i) (C i)
    rw [hprod]
    exact hb i
  have hsI : ∀ᵐ t ∂volume.restrict I, ∀ i : Observation,
      MemLp (fun x => v i (t, x)) 2 ((volume : Measure Plane).restrict K) :=
    (ae_all_iff.2 hs).filter_mono (ae_mono (Measure.restrict_mono hIJ le_rfl))
  have ht := spatial_tests_of_joint_limits hI hJ hK hIJ v hm C hb hw
  filter_upwards [hsI, ht] with t hs' ht'
  intro w φ hφ hc hφK
  exact weak_vector_identity_on (fun i x => v i (t, x)) hs' ht' w hφ hc hφK

/-- A countable spatial exhaustion removes the region restriction in the
actual vector tests. The same time must have a cylinder containing the
whole support; pairwise local identities do not replace this condition. -/
theorem ae_hasWeakFDeriv_of_drift_limits {I : Set ℝ} (hI : MeasurableSet I)
    (J Ik : ℕ → Set ℝ) (K : ℕ → Set Plane)
    (hIk : ∀ k, IsOpen (Ik k)) (hJ : ∀ k, IsCompact (J k))
    (hK : ∀ k, IsCompact (K k)) (hIJ : ∀ k, Ik k ⊆ J k)
    (hcover : ∀ t ∈ I, ∀ S : Set Plane, IsCompact S →
      ∃ k, t ∈ Ik k ∧ S ⊆ K k)
    (v : Observation → (ℝ × Plane) → ℝ)
    (hm : ∀ i, Measurable (v i)) (C : ℕ → Observation → ℝ≥0)
    (hb : ∀ k i, ∀ᵐ p ∂volume.restrict (J k ×ˢ K k), |v i p| ≤ C k i)
    (hw : ∀ k i j (Φ : ℝ × Plane → ℝ), ContDiff ℝ ∞ Φ → HasCompactSupport Φ →
      tsupport Φ ⊆ J k ×ˢ K k →
        (∫ p in J k ×ˢ K k, v (i, none) p * directional (spaceDirection j) Φ p) =
          -(∫ p in J k ×ˢ K k, v (i, some j) p * Φ p)) :
    ∀ᵐ t ∂volume.restrict I,
      CIVSobolevRepresentative.HasWeakFDeriv
        (fun x => vector (fun i => v (i, none) (t, x)))
        (fun x => derivative (fun i j => v (i, some j) (t, x))) volume := by
  have ht (k : ℕ) : ∀ᵐ t : ℝ, t ∈ Ik k → ∀ w : Plane,
      ∀ φ : Plane → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ K k →
        (∫ x in K k,
          directional w φ x • vector (fun i => v (i, none) (t, x)) +
            φ x • derivative (fun i j => v (i, some j) (t, x)) w) = 0 :=
    ae_imp_of_ae_restrict
      (ae_weak_vector_identity_of_drift_limit (hIk k) (hJ k) (hK k) (hIJ k)
        v hm (C k) (hb k) (hw k))
  filter_upwards [ae_restrict_of_ae (ae_all_iff.2 ht), ae_restrict_mem hI] with t ht' htI
  intro w φ hφ hc
  obtain ⟨k, htk, hφK⟩ := hcover t htI (tsupport φ) hc.isCompact
  have he := ht' k htk w φ hφ hc hφK
  have heq : (∫ x in K k,
      directional w φ x • vector (fun i => v (i, none) (t, x)) +
        φ x • derivative (fun i j => v (i, some j) (t, x)) w) =
      ∫ x, directional w φ x • vector (fun i => v (i, none) (t, x)) +
        φ x • derivative (fun i j => v (i, some j) (t, x)) w := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hx
    have hxφ : x ∉ tsupport φ := fun hx' => hx (hφK hx')
    simp [directional, fderiv_of_notMem_tsupport ℝ hxφ,
      image_eq_zero_of_notMem_tsupport hxφ]
  rw [heq] at he
  exact he


private theorem locallyIntegrable_of_ae_bound {F : Type*} [NormedAddCommGroup F]
    {f : Plane → F} {C : ℝ} (hf : AEStronglyMeasurable f volume)
    (hb : ∀ᵐ x, ‖f x‖ ≤ C) : LocallyIntegrable f volume := by
  rw [locallyIntegrable_iff]
  intro K hK
  exact (integrableOn_const (C := C) hK.measure_ne_top).mono' hf.restrict
    (ae_restrict_of_ae hb)

/-- Finite reconstruction retains explicit uniform velocity and
derivative constants from the original scalar observations. -/
theorem reconstructed_bounds
    (a : Observation → ℝ) (C : Observation → ℝ≥0)
    (hb : ∀ i, |a i| ≤ C i) :
    ‖vector (fun i => a (i, none))‖ ≤ (∑ i, C (i, none) : ℝ≥0) ∧
      ‖derivative (fun i j => a (i, some j))‖ ≤ (∑ j, ∑ i, C (i, some j) : ℝ≥0) := by
  constructor
  · apply (norm_vector_le _).trans
    simpa only [NNReal.coe_sum] using Finset.sum_le_sum (fun i _ => hb (i, none))
  · apply (norm_derivative_le _).trans
    simpa only [NNReal.coe_sum] using Finset.sum_le_sum (fun j _ =>
      Finset.sum_le_sum (fun i _ => hb (i, some j)))

/-- Actual cylinder limits give bounded Sobolev slices on the full
spatial domain. The weak derivative and both local integrability facts
are conclusions, not independently supplied vector witnesses. -/
theorem ae_sobolev_slices_of_drift_limits {I : Set ℝ} (hI : MeasurableSet I)
    (J Ik : ℕ → Set ℝ) (K : ℕ → Set Plane)
    (hIk : ∀ k, IsOpen (Ik k)) (hJ : ∀ k, IsCompact (J k))
    (hK : ∀ k, IsCompact (K k)) (hIJ : ∀ k, Ik k ⊆ J k)
    (hcover : ∀ t ∈ I, ∀ S : Set Plane, IsCompact S →
      ∃ k, t ∈ Ik k ∧ S ⊆ K k)
    (v : Observation → (ℝ × Plane) → ℝ)
    (hm : ∀ i, Measurable (v i)) (C : Observation → ℝ≥0)
    (hb : ∀ k i, ∀ᵐ p ∂volume.restrict (J k ×ˢ K k), |v i p| ≤ C i)
    (hw : ∀ k i j (Φ : ℝ × Plane → ℝ), ContDiff ℝ ∞ Φ → HasCompactSupport Φ →
      tsupport Φ ⊆ J k ×ˢ K k →
        (∫ p in J k ×ˢ K k, v (i, none) p * CIVPartialDiffusion.directional (spaceDirection j) Φ p) =
          -(∫ p in J k ×ˢ K k, v (i, some j) p * Φ p)) :
    ∀ᵐ t ∂volume.restrict I,
      HasWeakFDeriv (fun x => vector (fun i => v (i, none) (t, x)))
        (fun x => derivative (fun i j => v (i, some j) (t, x))) volume ∧
      LocallyIntegrable (fun x => vector (fun i => v (i, none) (t, x))) volume ∧
      LocallyIntegrable (fun x => derivative (fun i j => v (i, some j) (t, x))) volume ∧
      (∀ᵐ x, ‖derivative (fun i j => v (i, some j) (t, x))‖ ≤
        (∑ j, ∑ i, C (i, some j) : ℝ≥0)) ∧
      (∀ᵐ x, ‖vector (fun i => v (i, none) (t, x))‖ ≤ (∑ i, C (i, none) : ℝ≥0)) := by
  have hcover' (t : ℝ) (ht : t ∈ I) (x : Plane) :
      ∃ k, t ∈ J k ∧ x ∈ K k := by
    obtain ⟨k, htk, hxk⟩ := hcover t ht {x} isCompact_singleton
    exact ⟨k, hIJ k htk, hxk (by simp)⟩
  have hbs := CIVDriftSobolevLimit.ae_slice_bounds_of_cylinders (μ := (volume : Measure Plane)) hI J K hcover' v C hb
  have hws := ae_hasWeakFDeriv_of_drift_limits hI J Ik K hIk hJ hK hIJ hcover
    v hm (fun _ => C) hb hw
  filter_upwards [hws, hbs] with t hwt hbt
  have hbounds := hbt.mono fun x hx => reconstructed_bounds (fun i => v i (t, x)) C hx
  have hfv : Measurable (fun x => vector (fun i => v (i, none) (t, x))) :=
    measurable_vector (fun i => (hm (i, none)).comp (measurable_const.prodMk measurable_id))
  have hgd : Measurable (fun x => derivative (fun i j => v (i, some j) (t, x))) :=
    measurable_derivative (fun i j =>
      (hm (i, some j)).comp (measurable_const.prodMk measurable_id))
  exact ⟨hwt, locallyIntegrable_of_ae_bound hfv.aestronglyMeasurable (hbounds.mono fun _ h => h.1),
    locallyIntegrable_of_ae_bound hgd.aestronglyMeasurable (hbounds.mono fun _ h => h.2),
    hbounds.mono (fun _ h => h.2), hbounds.mono (fun _ h => h.1)⟩


theorem hasLocalSobolevBounds_of_drift_limits {I : Set ℝ} (hI : MeasurableSet I)
    (J Ik : ℕ → Set ℝ) (K : ℕ → Set Plane)
    (hIk : ∀ k, IsOpen (Ik k)) (hJ : ∀ k, IsCompact (J k))
    (hK : ∀ k, IsCompact (K k)) (hIJ : ∀ k, Ik k ⊆ J k)
    (hcover : ∀ t ∈ I, ∀ S : Set Plane, IsCompact S →
      ∃ k, t ∈ Ik k ∧ S ⊆ K k)
    (v : Observation → (ℝ × Plane) → ℝ)
    (hm : ∀ i, Measurable (v i)) (C : Observation → ℝ≥0)
    (hb : ∀ k i, ∀ᵐ p ∂volume.restrict (J k ×ˢ K k), |v i p| ≤ C i)
    (hw : ∀ k i j (Φ : ℝ × Plane → ℝ), ContDiff ℝ ∞ Φ → HasCompactSupport Φ →
      tsupport Φ ⊆ J k ×ˢ K k →
        (∫ p in J k ×ˢ K k, v (i, none) p * CIVPartialDiffusion.directional (spaceDirection j) Φ p) =
          -(∫ p in J k ×ˢ K k, v (i, some j) p * Φ p))
    (q : ℝ × Plane → ℝ) (M : ℝ≥0)
    (hq : ∀ k, ∀ᵐ p ∂volume.restrict (J k ×ˢ K k), |q p| ≤ M) :
    CIVComparisonOn.HasLocalSobolevBounds I
      (fun t => pushVector (fun x => vector (fun i => v (i, none) (t, x))))
      (fun t y => q (t, coordinates.symm y)) (spatialMeasure volume) := by
  let : (volume : Measure Plane).IsAddHaarMeasure := by
    change Measure.IsAddHaarMeasure ((volume : Measure ℝ).prod (volume : Measure ℝ))
    infer_instance
  have hcover' (t : ℝ) (ht : t ∈ I) (x : Plane) :
      ∃ k, t ∈ J k ∧ x ∈ K k := by
    obtain ⟨k, htk, hxk⟩ := hcover t ht {x} isCompact_singleton
    exact ⟨k, hIJ k htk, hxk (by simp)⟩
  have hqs := CIVDriftSobolevLimit.ae_slice_bounds_of_cylinders (μ := (volume : Measure Plane)) (ι := Unit) hI J K hcover'
    (fun _ => q) (fun _ => M) (fun k _ => hq k)
  have hgood := ae_sobolev_slices_of_drift_limits hI J Ik K hIk hJ hK hIJ hcover v hm C hb hw
  let D : ℝ≥0 := ∑ j, ∑ i, C (i, some j)
  let P : ℝ≥0 := ∑ i, C (i, none)
  let L : ℝ≥0 := ‖coordinates.toContinuousLinearMap‖₊ * D *
    ‖coordinates.symm.toContinuousLinearMap‖₊
  intro a b _ hsub
  refine ⟨L, ‖coordinates.toContinuousLinearMap‖ * P, M, by positivity, M.coe_nonneg, ?_⟩
  have hgoodab := hgood.filter_mono (ae_mono (Measure.restrict_mono hsub le_rfl))
  have hqab := hqs.filter_mono (ae_mono (Measure.restrict_mono hsub le_rfl))
  filter_upwards [hgoodab, hqab] with t ht hqt
  obtain ⟨hwt, hfi, hgi, hgb, hfb⟩ := ht
  let f : Plane → Plane := fun x => vector (fun i => v (i, none) (t, x))
  let g : Plane → Plane →L[ℝ] Plane :=
    fun x => derivative (fun i j => v (i, some j) (t, x))
  refine ⟨pushDerivative g, hasWeakFDeriv_push hwt hfi hgi,
    locallyIntegrable_pushVector hfi, locallyIntegrable_pushDerivative hgi, ?_, ?_, ?_⟩
  · change ∀ᵐ y ∂(volume : Measure Plane).map coordinates.toHomeomorph.toMeasurableEquiv,
      ‖pushDerivative g y‖ ≤ L
    rw [coordinates.toHomeomorph.toMeasurableEquiv.measurableEmbedding.ae_map_iff]
    filter_upwards [hgb] with x hx
    apply (norm_pushDerivative_le g (coordinates x)).trans
    dsimp only [L]
    simp only [NNReal.coe_mul, coe_nnnorm]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (by simpa only [g, ContinuousLinearEquiv.symm_apply_apply]
        using hx) (norm_nonneg _)) (norm_nonneg _)
  · change ∀ᵐ y ∂(volume : Measure Plane).map coordinates.toHomeomorph.toMeasurableEquiv,
      ‖pushVector f y‖ ≤ ‖coordinates.toContinuousLinearMap‖ * P
    rw [coordinates.toHomeomorph.toMeasurableEquiv.measurableEmbedding.ae_map_iff]
    filter_upwards [hfb] with x hx
    exact (norm_pushVector_le f (coordinates x)).trans
      (mul_le_mul_of_nonneg_left (by simpa only [f, ContinuousLinearEquiv.symm_apply_apply]
        using hx) (norm_nonneg _))
  · change ∀ᵐ y ∂(volume : Measure Plane).map coordinates.toHomeomorph.toMeasurableEquiv,
      |q (t, coordinates.symm y)| ≤ M
    rw [coordinates.toHomeomorph.toMeasurableEquiv.measurableEmbedding.ae_map_iff]
    filter_upwards [hqt] with x hx
    change |q (t, coordinates.symm (coordinates x))| ≤ M
    simpa only [ContinuousLinearEquiv.symm_apply_apply] using hx ()


end Mettapedia.FluidDynamics.NavierStokes.CIVRecedingSobolevSlices
