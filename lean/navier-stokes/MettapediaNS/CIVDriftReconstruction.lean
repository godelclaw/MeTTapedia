import MettapediaNS.CIVDriftCompactness
import MettapediaNS.CIVSobolevRepresentative

/-!
# Reconstructing the drift and its derivative from the same observations

The five scalar velocity observations and the 25 derivative observations
determine a vector field and a continuous linear derivative. Coordinate
identities identify their entries and diagonal contraction. Reconstruction
uses those same observations; it does not select an independent drift.
The actual space-time limit identities give a vector weak derivative on
common time slices. A countable cylinder cover extends it to the full
spatial domain. The product-max norm is retained throughout.
-/

set_option autoImplicit false
noncomputable section

namespace Mettapedia.FluidDynamics.NavierStokes.CIVDriftReconstruction

open Set Filter Function MeasureTheory Module
open CIVPotentialLift CIVPartialDiffusion CIVDriftCompactness
open scoped Topology ContDiff NNReal

/-- A coordinate direction in the product-max lifted space. -/
def basisVector (i : Coordinate) : LiftSpace := (direction i).2

/-- Reconstruct a vector from the five actual scalar observations. -/
def vector (a : Coordinate → ℝ) : LiftSpace := ∑ i, a i • basisVector i

theorem coordinate_basisVector (i j : Coordinate) :
    coordinate i (basisVector j) = if i = j then 1 else 0 := by
  cases i <;> cases j <;>
    simp [coordinate, basisVector, direction, radialDirection, axialDirection,
      EuclideanSpace.basisFun_apply, eq_comm]

theorem coordinate_vector (a : Coordinate → ℝ) (i : Coordinate) :
    coordinate i (vector a) = a i := by
  cases i <;> simp [vector, map_sum, map_smul, coordinate_basisVector, smul_eq_mul, mul_ite]

theorem ext_coordinate {x y : LiftSpace} (h : ∀ i, coordinate i x = coordinate i y) : x = y := by
  ext j
  · exact h (.inl j)
  · exact h (.inr ())

theorem vector_coordinate (x : LiftSpace) : vector (fun i => coordinate i x) = x := by
  apply ext_coordinate
  intro i
  exact coordinate_vector _ _

/-- Joint measurability survives reconstruction of the actual components. -/
theorem measurable_vector {X : Type*} [MeasurableSpace X]
    {a : Coordinate → X → ℝ} (ha : ∀ i, Measurable (a i)) :
    Measurable (fun x => vector (fun i => a i x)) :=
  Finset.measurable_sum _ fun i _ => (ha i).smul measurable_const

theorem norm_basisVector (i : Coordinate) : ‖basisVector i‖ = 1 := by
  cases i <;> simp [basisVector, direction, radialDirection, axialDirection]

theorem coordinate_abs_le (i : Coordinate) (x : LiftSpace) : |coordinate i x| ≤ ‖x‖ := by
  cases i with
  | inl j =>
    simpa [coordinate, Real.norm_eq_abs] using
      (PiLp.norm_apply_le x.1 j).trans (norm_fst_le x)
  | inr j => simpa [coordinate, Real.norm_eq_abs] using norm_snd_le x

theorem norm_vector_le (a : Coordinate → ℝ) : ‖vector a‖ ≤ ∑ i, |a i| := by
  calc
    _ ≤ ∑ i, ‖a i • basisVector i‖ := norm_sum_le _ _
    _ = _ := by simp [norm_smul, norm_basisVector, Real.norm_eq_abs]

/-- Reconstruct the derivative by its actual columns. -/
def derivative (a : Coordinate → Coordinate → ℝ) : LiftSpace →L[ℝ] LiftSpace :=
  ∑ j, (coordinate j).smulRight (vector (fun i => a i j))

/-- The derivative matrix is jointly measurable because each of its
columns is formed from the same measurable scalar fields. -/
theorem measurable_derivative {X : Type*} [MeasurableSpace X]
    {a : Coordinate → Coordinate → X → ℝ} (ha : ∀ i j, Measurable (a i j)) :
    Measurable (fun x => derivative (fun i j => a i j x)) := by
  apply Finset.measurable_sum
  intro j _
  exact ((ContinuousLinearMap.smulRightL ℝ LiftSpace LiftSpace (coordinate j)).continuous.measurable).comp
    (measurable_vector (fun i => ha i j))

theorem derivative_apply (a : Coordinate → Coordinate → ℝ) (x : LiftSpace) :
    derivative a x = ∑ j, coordinate j x • vector (fun i => a i j) := by
  simp [derivative]

theorem coordinate_derivative (a : Coordinate → Coordinate → ℝ) (i : Coordinate)
    (x : LiftSpace) : coordinate i (derivative a x) = ∑ j, coordinate j x * a i j := by
  simp [derivative_apply, map_sum, map_smul, coordinate_vector, smul_eq_mul]

theorem coordinate_derivative_basisVector (a : Coordinate → Coordinate → ℝ)
    (i j : Coordinate) : coordinate i (derivative a (basisVector j)) = a i j := by
  simp [coordinate_derivative, coordinate_basisVector, ite_mul]

/-- The divergence observation remains the diagonal of this same matrix. -/
theorem diagonal_derivative (a : Coordinate → Coordinate → ℝ) :
    (∑ i, coordinate i (derivative a (basisVector i))) = ∑ i, a i i := by
  simp only [coordinate_derivative_basisVector]

private def coordinateBasis : Basis Coordinate ℝ LiftSpace :=
  (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.prod (Basis.singleton Unit ℝ)

private theorem coordinateBasis_repr (x : LiftSpace) (i : Coordinate) :
    coordinateBasis.repr x i = coordinate i x := by
  cases i <;> simp [coordinateBasis, coordinate, OrthonormalBasis.coe_toBasis_repr_apply]

private theorem coordinateBasis_apply (i : Coordinate) : coordinateBasis i = basisVector i := by
  cases i <;> ext <;>
    simp [coordinateBasis, basisVector, direction, radialDirection, axialDirection,
      Basis.prod_apply, EuclideanSpace.basisFun_apply]

/-- The diagonal is the basis-independent trace of the reconstructed
derivative, so the divergence observation is retained under changes of
coordinates. -/
theorem trace_derivative (a : Coordinate → Coordinate → ℝ) :
    LinearMap.trace ℝ LiftSpace (derivative a).toLinearMap = ∑ i, a i i := by
  rw [LinearMap.trace_eq_matrix_trace ℝ coordinateBasis]
  simp only [Matrix.trace, Matrix.diag_apply, LinearMap.toMatrix_apply, coordinateBasis_repr,
    coordinateBasis_apply, ContinuousLinearMap.coe_coe, coordinate_derivative_basisVector]

theorem linear_decomposition (L : LiftSpace →L[ℝ] ℝ) (w : LiftSpace) :
    L w = ∑ j, coordinate j w * L (basisVector j) := by
  conv_lhs => rw [← vector_coordinate w]
  simp [vector, map_sum, map_smul, smul_eq_mul]

theorem directional_decomposition (φ : LiftSpace → ℝ) (x w : LiftSpace) :
    directional w φ x = ∑ j, coordinate j w * directional (basisVector j) φ x :=
  linear_decomposition (fderiv ℝ φ x) w

/-- The finite coordinate bounds give an actual operator-norm bound,
with the dimension cost retained. -/
theorem norm_derivative_le (a : Coordinate → Coordinate → ℝ) :
    ‖derivative a‖ ≤ ∑ j, ∑ i, |a i j| := by
  apply ContinuousLinearMap.opNorm_le_bound
  · positivity
  intro x
  rw [derivative_apply]
  calc
    _ ≤ ∑ j, ‖coordinate j x • vector (fun i => a i j)‖ := norm_sum_le _ _
    _ = ∑ j, |coordinate j x| * ‖vector (fun i => a i j)‖ := by
      simp only [norm_smul, Real.norm_eq_abs]
    _ ≤ ∑ j, ‖x‖ * (∑ i, |a i j|) := by
      apply Finset.sum_le_sum
      intro j _
      exact mul_le_mul (coordinate_abs_le j x) (norm_vector_le _)
        (norm_nonneg _) (norm_nonneg _)
    _ = _ := by rw [← Finset.mul_sum]; ring

/-- Reconstruction recovers the original prelimit velocity exactly. -/
theorem vector_observation_eq_drift
    (B U : _root_.NavierStokes.AxisymmetricFields.Profile) (t : ℝ) (y : LiftSpace) :
    vector (fun i => observation B U (i, none) (t, y)) = drift B U t y := by
  simpa only [observation] using vector_coordinate (drift B U t y)

/-- Reconstructing the actual derivative observations commutes with
spatial differentiation of the prelimit velocity. -/
theorem derivative_observation_eq_fderiv
    {B U : _root_.NavierStokes.AxisymmetricFields.Profile}
    (hB : ContDiff ℝ ∞ B) (hU : ContDiff ℝ ∞ U) (t : ℝ) (y : LiftSpace) :
    derivative (fun i j => observation B U (i, some j) (t, y)) =
      fderiv ℝ (drift B U t) y := by
  apply ContinuousLinearMap.ext
  intro w
  apply ext_coordinate
  intro i
  rw [coordinate_derivative]
  have he := linear_decomposition
    ((coordinate i).comp (fderiv ℝ (drift B U t) y)) w
  rw [show coordinate i (fderiv ℝ (drift B U t) y w) =
      ((coordinate i).comp (fderiv ℝ (drift B U t) y)) w from rfl, he]
  apply Finset.sum_congr rfl
  intro j _
  rw [observation_derivative_eq hB hU]
  rfl

/-- Finite reconstruction commutes with integration of its actual scalar
components. The integrability requirement is retained. -/
theorem integral_vector {X : Type*} [MeasurableSpace X] {μ : Measure X}
    (a : Coordinate → X → ℝ) (ha : ∀ i, Integrable (a i) μ) :
    (∫ x, vector (fun i => a i x) ∂μ) = vector (fun i => ∫ x, a i x ∂μ) := by
  change (∫ x, ∑ i, a i x • basisVector i ∂μ) = ∑ i, (∫ x, a i x ∂μ) • basisVector i
  rw [integral_finsetSum _ (fun i _ => (ha i).smul_const (basisVector i))]
  simp only [integral_smul_const]

/-- Coordinate weak identities reconstruct the vector weak derivative
against every direction, using the same scalar fields. The integrability
comes from the actual L2 slices, not from a presumed vector derivative. -/
theorem weak_vector_identity_on {μ : Measure LiftSpace} [μ.IsAddHaarMeasure]
    {K : Set LiftSpace} (a : Coordinate × Option Coordinate → LiftSpace → ℝ)
    (ha : ∀ i, MemLp (a i) 2 (μ.restrict K))
    (hw : ∀ i j (φ : LiftSpace → ℝ), ContDiff ℝ ∞ φ → HasCompactSupport φ →
      tsupport φ ⊆ K →
        (∫ x in K, a (i, none) x * directional (basisVector j) φ x ∂μ) +
          (∫ x in K, a (i, some j) x * φ x ∂μ) = 0)
    (w : LiftSpace) {φ : LiftSpace → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hc : HasCompactSupport φ) (hφK : tsupport φ ⊆ K) :
    (∫ x in K,
      directional w φ x • vector (fun i => a (i, none) x) +
        φ x • derivative (fun i j => a (i, some j) x) w ∂μ) = 0 := by
  have hφ2 : MemLp φ 2 (μ.restrict K) :=
    (hφ.continuous.memLp_of_hasCompactSupport hc).restrict K
  have hdφ (j : Coordinate) : MemLp (directional (basisVector j) φ) 2 (μ.restrict K) :=
    ((directional_smooth hφ _).continuous.memLp_of_hasCompactSupport
      (directional_compact hc _)).restrict K
  have hia (i j : Coordinate) :
      Integrable (fun x => a (i, none) x * directional (basisVector j) φ x) (μ.restrict K) := by
    convert (ha (i, none)).integrable_mul (hdφ j) using 1
    rfl
  have hib (i j : Coordinate) :
      Integrable (fun x => a (i, some j) x * φ x) (μ.restrict K) := by
    convert (ha (i, some j)).integrable_mul hφ2 using 1
    rfl
  let term (i j : Coordinate) (x : LiftSpace) : ℝ :=
    a (i, none) x * directional (basisVector j) φ x + a (i, some j) x * φ x
  have hit (i j : Coordinate) : Integrable (term i j) (μ.restrict K) := (hia i j).add (hib i j)
  have htz (i j : Coordinate) : (∫ x in K, term i j x ∂μ) = 0 := by
    dsimp only [term]
    rw [integral_add (hia i j) (hib i j)]
    exact hw i j φ hφ hc hφK
  let z (i : Coordinate) (x : LiftSpace) : ℝ :=
    ∑ j, coordinate j w * term i j x
  have hiz (i : Coordinate) : Integrable (z i) (μ.restrict K) :=
    integrable_finsetSum _ (fun j _ => (hit i j).const_mul (coordinate j w))
  have hzi (i : Coordinate) : (∫ x in K, z i x ∂μ) = 0 := by
    change (∫ x in K, ∑ j, coordinate j w * term i j x ∂μ) = 0
    rw [integral_finsetSum _ (fun j _ => (hit i j).const_mul (coordinate j w))]
    simp only [integral_const_mul, htz, mul_zero, Finset.sum_const_zero]
  have he (x : LiftSpace) :
      directional w φ x • vector (fun i => a (i, none) x) +
        φ x • derivative (fun i j => a (i, some j) x) w = vector (fun i => z i x) := by
    apply ext_coordinate
    intro i
    simp only [map_add, map_smul, coordinate_vector, coordinate_derivative, smul_eq_mul]
    dsimp only [z, term]
    rw [directional_decomposition φ x w]
    simp only [Finset.sum_mul, Finset.mul_sum]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    ring
  simp_rw [he]
  rw [integral_vector z hiz]
  simp only [hzi, vector, zero_smul, Finset.sum_const_zero]

/-- The actual common drift limits satisfy the vector weak derivative
identity on the same good-time set, for every direction and compact test.
The L2 slices and coordinate identities are derived from the supplied
space-time bounds and derivative tests. -/
theorem ae_weak_vector_identity_of_drift_limit {I J : Set ℝ} {K : Set LiftSpace}
    (hI : IsOpen I) (hJ : IsCompact J) (hK : IsCompact K) (hIJ : I ⊆ J)
    (v : Coordinate × Option Coordinate → (ℝ × LiftSpace) → ℝ)
    (hm : ∀ i, Measurable (v i)) (C : Coordinate × Option Coordinate → ℝ≥0)
    (hb : ∀ i, ∀ᵐ p ∂volume.restrict (J ×ˢ K), |v i p| ≤ C i)
    (hw : ∀ i j (Φ : ℝ × LiftSpace → ℝ), ContDiff ℝ ∞ Φ → HasCompactSupport Φ →
      tsupport Φ ⊆ J ×ˢ K →
        (∫ p in J ×ˢ K, v (i, none) p * directional (direction j) Φ p) =
          -(∫ p in J ×ˢ K, v (i, some j) p * Φ p)) :
    ∀ᵐ t ∂volume.restrict I, ∀ w : LiftSpace, ∀ φ : LiftSpace → ℝ,
      ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ K →
        (∫ x in K,
          directional w φ x • vector (fun i => v (i, none) (t, x)) +
            φ x • derivative (fun i j => v (i, some j) (t, x)) w) = 0 := by
  let : (volume : Measure LiftSpace).IsAddHaarMeasure := by
    change Measure.IsAddHaarMeasure
      ((volume : Measure (EuclideanSpace ℝ (Fin 4))).prod (volume : Measure ℝ))
    infer_instance
  let : IsFiniteMeasure ((volume : Measure LiftSpace).restrict K) :=
    isFiniteMeasure_restrict.mpr hK.measure_lt_top.ne
  have hprod : (volume.restrict J).prod ((volume : Measure LiftSpace).restrict K) =
      (volume : Measure (ℝ × LiftSpace)).restrict (J ×ˢ K) := Measure.prod_restrict J K
  have hs (i : Coordinate × Option Coordinate) :
      ∀ᵐ t ∂volume.restrict J,
        MemLp (fun x => v i (t, x)) 2 ((volume : Measure LiftSpace).restrict K) := by
    apply CIVWeakSliceFields.slices_memLp_of_bound (hm i) (C i)
    rw [hprod]
    exact hb i
  have hsI : ∀ᵐ t ∂volume.restrict I, ∀ i : Coordinate × Option Coordinate,
      MemLp (fun x => v i (t, x)) 2 ((volume : Measure LiftSpace).restrict K) :=
    (ae_all_iff.2 hs).filter_mono (ae_mono (Measure.restrict_mono hIJ le_rfl))
  have ht := spatial_tests_of_drift_limit hI hJ hK hIJ v hm C hb hw
  filter_upwards [hsI, ht] with t hs' ht'
  intro w φ hφ hc hφK
  exact weak_vector_identity_on (fun i x => v i (t, x)) hs' ht' w hφ hc hφK

/-- A countable spatial exhaustion removes the region restriction in the
actual vector tests. The same time must have a cylinder containing the
whole support; pairwise local identities do not replace this condition. -/
theorem ae_hasWeakFDeriv_of_drift_limits {I : Set ℝ} (hI : MeasurableSet I)
    (J Ik : ℕ → Set ℝ) (K : ℕ → Set LiftSpace)
    (hIk : ∀ k, IsOpen (Ik k)) (hJ : ∀ k, IsCompact (J k))
    (hK : ∀ k, IsCompact (K k)) (hIJ : ∀ k, Ik k ⊆ J k)
    (hcover : ∀ t ∈ I, ∀ S : Set LiftSpace, IsCompact S →
      ∃ k, t ∈ Ik k ∧ S ⊆ K k)
    (v : Coordinate × Option Coordinate → (ℝ × LiftSpace) → ℝ)
    (hm : ∀ i, Measurable (v i)) (C : ℕ → Coordinate × Option Coordinate → ℝ≥0)
    (hb : ∀ k i, ∀ᵐ p ∂volume.restrict (J k ×ˢ K k), |v i p| ≤ C k i)
    (hw : ∀ k i j (Φ : ℝ × LiftSpace → ℝ), ContDiff ℝ ∞ Φ → HasCompactSupport Φ →
      tsupport Φ ⊆ J k ×ˢ K k →
        (∫ p in J k ×ˢ K k, v (i, none) p * directional (direction j) Φ p) =
          -(∫ p in J k ×ˢ K k, v (i, some j) p * Φ p)) :
    ∀ᵐ t ∂volume.restrict I,
      CIVSobolevRepresentative.HasWeakFDeriv
        (fun x => vector (fun i => v (i, none) (t, x)))
        (fun x => derivative (fun i j => v (i, some j) (t, x))) volume := by
  have ht (k : ℕ) : ∀ᵐ t : ℝ, t ∈ Ik k → ∀ w : LiftSpace,
      ∀ φ : LiftSpace → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ K k →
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

end Mettapedia.FluidDynamics.NavierStokes.CIVDriftReconstruction
