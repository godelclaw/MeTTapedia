import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.Probability.Distributions.Gaussian.Multivariate

/-!
# Variance after linear constraints

Project a standard Gaussian onto the null space of the observations.
In any chosen subspace the loss in mean squared norm is at most the
rank of the observation map. This allows auxiliary Gaussian coordinates
in the observations without charging their number to the error.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Module ProbabilityTheory
open scoped RealInnerProductSpace

namespace Mettapedia.ProbabilityTheory.GaussianTrace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (F K : Submodule ℝ E)

def overlap : ℝ :=
  LinearMap.trace ℝ E (F.starProjection.toLinearMap * K.starProjection.toLinearMap)

theorem symm : overlap F K = overlap K F := LinearMap.trace_mul_comm ℝ _ _

theorem split : overlap F K + overlap F Kᗮ = (finrank ℝ F : ℝ) := by
  have hp : LinearMap.IsProj F F.starProjection.toLinearMap :=
    ⟨fun x => F.starProjection_apply_mem x, fun _ hx =>
      Submodule.starProjection_eq_self_iff.mpr hx⟩
  unfold overlap
  rw [← map_add, ← mul_add, ← hp.trace]
  have hi : K.starProjection.toLinearMap + Kᗮ.starProjection.toLinearMap =
      (1 : E →ₗ[ℝ] E) := by
    ext x
    simp [Submodule.starProjection_orthogonal]
  rw [hi, mul_one]

private theorem sandwich : overlap F K =
    LinearMap.trace ℝ E (F.starProjection.toLinearMap *
    (K.starProjection.toLinearMap * F.starProjection.toLinearMap)) := by
  have hi : F.starProjection.toLinearMap * F.starProjection.toLinearMap =
      F.starProjection.toLinearMap := by
    ext x
    exact Submodule.starProjection_eq_self_iff.mpr (F.starProjection_apply_mem x)
  rw [← mul_assoc, LinearMap.trace_mul_comm, ← mul_assoc, hi]
  rfl

private theorem inner_eq (x : E) :
    ⟪x, (F.starProjection.toLinearMap *
      (K.starProjection.toLinearMap * F.starProjection.toLinearMap)) x⟫ =
    ⟪K.starProjection (F.starProjection x), K.starProjection (F.starProjection x)⟫ := by
  change ⟪x, F.starProjection (K.starProjection (F.starProjection x))⟫ = _
  rw [← F.inner_starProjection_left_eq_right, K.inner_starProjection_left_eq_right
    (F.starProjection x) (K.starProjection (F.starProjection x)),
    Submodule.starProjection_eq_self_iff.mpr (K.starProjection_apply_mem _)]

theorem nonneg : 0 ≤ overlap F K := by
  rw [sandwich, LinearMap.trace_eq_sum_inner _ (stdOrthonormalBasis ℝ E)]
  refine Finset.sum_nonneg fun i _ => ?_
  rw [inner_eq F K]
  exact real_inner_self_nonneg

theorem upper : overlap F K ≤ finrank ℝ F := by
  rw [← split F K]
  exact le_add_of_nonneg_right (nonneg _ _)

/-- The observation map can mix all coordinates, including coordinates
outside the subspace whose variance we measure. -/
theorem bounds {G : Type*} [AddCommGroup G] [Module ℝ G] [FiniteDimensional ℝ G]
    (m : E →ₗ[ℝ] G) :
    (finrank ℝ F : ℝ) - finrank ℝ G ≤ overlap F m.ker ∧
    overlap F m.ker ≤ finrank ℝ F := by
  refine ⟨?_, upper _ _⟩
  have hd : finrank ℝ m.kerᗮ ≤ finrank ℝ G := by
    have := m.ker.finrank_add_finrank_orthogonal
    have := m.finrank_range_add_finrank_ker
    have := m.range.finrank_le
    omega
  have hl : overlap F m.kerᗮ ≤ finrank ℝ G := by
    rw [symm]
    exact (upper _ _).trans (by exact_mod_cast hd)
  linarith [split F m.ker]

theorem projected [MeasurableSpace E] [BorelSpace E] :
    ∫ x, ‖F.starProjection (K.starProjection x)‖ ^ 2 ∂stdGaussian E = overlap F K := by
  let b := stdOrthonormalBasis ℝ E
  have h : MemLp id 2 (stdGaussian E) := IsGaussian.memLp_two_id
  rw [sandwich, LinearMap.trace_eq_sum_inner _ b]
  simp_rw [← b.sum_sq_inner_right, ← F.inner_starProjection_left_eq_right,
    ← K.inner_starProjection_left_eq_right]
  rw [integral_finsetSum _ (f := fun i x => ⟪K.starProjection (F.starProjection (b i)), x⟫ ^ 2)
    (fun i _ => (h.const_inner (𝕜 := ℝ) (K.starProjection (F.starProjection (b i)))).integrable_sq)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [inner_eq F K]
  let v := K.starProjection (F.starProjection (b i))
  have hi := covarianceBilin_apply h v v
  rw [covarianceBilin_stdGaussian, innerSL_apply_apply] at hi
  simpa only [id_eq, integral_id_stdGaussian, sub_zero, sq] using hi.symm

end Mettapedia.ProbabilityTheory.GaussianTrace
