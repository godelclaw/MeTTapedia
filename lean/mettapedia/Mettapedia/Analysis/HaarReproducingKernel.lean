import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic

/-!
# Reproducing finite-dimensional spaces of continuous functions

On a compact group, a finite-dimensional left-invariant space with
probability Haar measure admits a real reproducing kernel bounded
pointwise by the dimension. The kernel may change sign.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory
open scoped RealInnerProductSpace

namespace Mettapedia.Analysis.HaarReproducingKernel

variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    [CompactSpace X] (μ : Measure X) [IsProbabilityMeasure μ] [μ.IsOpenPosMeasure]
    (V : Submodule ℝ C(X, ℝ)) [FiniteDimensional ℝ V]

/-- Pull a continuous basis back from the finite-dimensional image in L². -/
theorem continuous_basis :
    ∃ (n : ℕ) (f : Fin n → C(X, ℝ)), n = Module.finrank ℝ V ∧
      (∀ i, f i ∈ V) ∧
      (∀ i, (∫ y, f i y * f i y ∂μ) = 1) ∧
      ∀ g ∈ V, ∀ x, (∑ i, f i x * ∫ y, g y * f i y ∂μ) = g x := by
  let L : C(X, ℝ) →ₗ[ℝ] Lp ℝ 2 μ := (ContinuousMap.toLp 2 μ ℝ).toLinearMap
  let W := V.map L
  let e : V ≃ₗ[ℝ] W :=
    Submodule.equivMapOfInjective L (ContinuousMap.toLp_injective μ) V
  let b := stdOrthonormalBasis ℝ W
  let f := fun i => (e.symm (b i) : C(X, ℝ))
  have hpair (i) (g : V) :
      ⟪b i, e g⟫ = ∫ y, g.val y * f i y ∂μ := by
    conv_lhs => lhs; rw [← e.apply_symm_apply (b i)]
    rw [Submodule.coe_inner]
    change ⟪ContinuousMap.toLp 2 μ ℝ (f i), ContinuousMap.toLp 2 μ ℝ g.val⟫ = _
    simp [MeasureTheory.ContinuousMap.inner_toLp]
  refine ⟨_, f, e.finrank_eq.symm, fun i => (e.symm (b i)).property, ?_, ?_⟩
  · intro i
    have h := hpair i (e.symm (b i))
    simp only [e.apply_symm_apply, b.inner_eq_ite, ↓reduceIte] at h
    exact h.symm
  · intro g hg x
    let v : V := ⟨g, hg⟩
    have h := congrArg e.symm (b.sum_repr' (e v))
    rw [map_sum, e.symm_apply_apply] at h
    simp_rw [map_smul, hpair] at h
    have h' := congrArg (fun t : V => V.subtype t x) h
    simp only [map_sum, map_smul, ContinuousMap.sum_apply, ContinuousMap.smul_apply,
      smul_eq_mul, Submodule.subtype_apply] at h'
    refine Eq.trans (Finset.sum_congr rfl ?_) h'
    exact fun i _ => mul_comm _ _


/-- The diagonal of the continuous reproducing kernel has integral equal to rank. -/
theorem exists_kernel :
    ∃ K : X → C(X, ℝ), (∀ x, K x ∈ V) ∧ (∀ x y, K x y = K y x) ∧
      (∀ g ∈ V, ∀ x, (∫ y, g y * K x y ∂μ) = g x) ∧
      (∫ x, K x x ∂μ) = Module.finrank ℝ V := by
  obtain ⟨n, f, hn, hf, hunit, hrep⟩ := continuous_basis μ V
  let K := fun (x : X) => ∑ i, f i x • f i
  have he (x y : X) : K x y = ∑ i, f i x * f i y := by
    simp [K, ContinuousMap.sum_apply]
  refine ⟨K, fun x => V.sum_mem fun i _ => V.smul_mem _ (hf i), ?_, ?_, ?_⟩
  · intro x y
    rw [he, he]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  · intro g hg x
    simp_rw [he, Finset.mul_sum, mul_left_comm (g _) (f _ x)]
    rw [integral_finsetSum]
    · simp_rw [integral_const_mul]
      exact hrep g hg x
    · exact fun i _ => Continuous.integrable_of_hasCompactSupport (by fun_prop)
        (HasCompactSupport.of_compactSpace _)
  · simp_rw [he]
    rw [integral_finsetSum]
    · simp [hunit, hn]
    · exact fun i _ => Continuous.integrable_of_hasCompactSupport (by fun_prop)
        (HasCompactSupport.of_compactSpace _)

omit [CompactSpace X] [BorelSpace X] [μ.IsOpenPosMeasure]
    [IsProbabilityMeasure μ] [FiniteDimensional ℝ V] in
/-- An invariant change of variables preserves the kernel. -/
lemma invariant {K : X → C(X, ℝ)} (hK : ∀ x, K x ∈ V) (hs : ∀ x y, K x y = K y x)
    (hrep : ∀ g ∈ V, ∀ x, (∫ y, g y * K x y ∂μ) = g x)
    (σ : X ≃ X)
    (hv : ∀ f ∈ V, ∃ g ∈ V, ∀ x, g x = f (σ x))
    (hw : ∀ f ∈ V, ∃ g ∈ V, ∀ x, g x = f (σ.symm x))
    (hμ : ∀ f : X → ℝ, (∫ y, f (σ y) ∂μ) = ∫ y, f y ∂μ) (x y : X) :
    K (σ x) (σ y) = K x y := by
  obtain ⟨g, hg, he⟩ := hv _ (hK (σ x))
  obtain ⟨g', hg', he'⟩ := hw _ (hK y)
  rw [← he, ← hrep g hg y, hs x y, ← σ.symm_apply_apply x, ← he', ← hrep g' hg' (σ x),
    ← hμ (fun z => g' z * K (σ x) z)]
  simp_rw [he, he', Equiv.symm_apply_apply]
  exact integral_congr_ae (Filter.Eventually.of_forall fun _ => mul_comm _ _)


variable [Group X] [MeasurableMul X] [μ.IsMulLeftInvariant]

/-- For an invariant space the kernel can be chosen with its absolute value
everywhere bounded by the dimension, including off the diagonal. -/
theorem bounded_kernel (hV : ∀ a : X, ∀ f ∈ V, ∃ g ∈ V, ∀ x, g x = f (a*x)) :
    ∃ K : X → C(X, ℝ), (∀ x, K x ∈ V) ∧ (∀ x y, K x y = K y x) ∧
      (∀ g ∈ V, ∀ x, (∫ y, g y * K x y ∂μ) = g x) ∧
      (∀ x, K x x = Module.finrank ℝ V) ∧ (∀ x y, |K x y| ≤ Module.finrank ℝ V) := by
  obtain ⟨K, hK, hs, hrep, ht⟩ := exists_kernel μ V
  have hd (x : X) : K x x = Module.finrank ℝ V := by
    have hc (z : X) : K z z = K x x := by
      let a := z * x⁻¹
      have hh := invariant μ V hK hs hrep (Equiv.mulLeft a) (hV a) (hV a⁻¹)
        (fun f => integral_mul_left_eq_self f a) x x
      simpa [a] using hh
    simp_rw [hc] at ht
    simpa using ht
  refine ⟨K, hK, hs, hrep, hd, ?_⟩
  let L : X → Lp ℝ 2 μ := fun x => ContinuousMap.toLp 2 μ ℝ (K x)
  have he (x y : X) : ⟪L x, L y⟫ = K y x := by
    unfold L
    rw [MeasureTheory.ContinuousMap.inner_toLp]
    simpa using hrep (K y) (hK y) x
  have hn (x : X) : ‖L x‖ ^ 2 = Module.finrank ℝ V := by
    rw [← real_inner_self_eq_norm_sq, he, hd]
  intro x y
  rw [← he]
  exact (abs_real_inner_le_norm _ _).trans (by
    nlinarith [hn x, hn y, sq_nonneg (‖L x‖ - ‖L y‖)])

end Mettapedia.Analysis.HaarReproducingKernel
