import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.MeasureTheory.Group.Integral

/-!
# Exact elimination of a finite-dimensional quadratic row map

Orthogonal projection onto the finite-dimensional range of a linear map
completes its squared norm exactly. Gauge kernels in the eliminated map
are allowed. An explicit preimage of the projection attains the minimum;
any uniform lower bound on the original cost passes to this minimum.

Haar translation gives the complete Gaussian integral factor, without
an omitted normalization. Normalized applications must additionally
establish a finite positive noise partition.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory
open scoped InnerProductSpace
namespace Mettapedia.Analysis.HilbertQuadraticElimination
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- The component of the retained row vector orthogonal to the eliminated row range. -/
def residual (L : E →ₗ[ℝ] F) (b : F) : F := b - L.range.starProjection b

/-- The attained squared-norm cost after eliminating every noise coordinate. -/
def eliminated (L : E →ₗ[ℝ] F) (b : F) : ℝ := ‖residual L b‖^2

/-- A noise translation attaining the orthogonal-projection minimum, including noninjective row maps. -/
lemma exists_shift (L : E →ₗ[ℝ] F) (b : F) :
    ∃ a : E, L a = -L.range.starProjection b := by
  exact L.range.neg_mem (L.range.orthogonalProjectionOnto b).property

lemma residual_orthogonal (L : E →ₗ[ℝ] F) (b : F) (a : E) :
    ⟪residual L b, L a⟫_ℝ = 0 :=
  Submodule.starProjection_inner_eq_zero _ _ ⟨a,rfl⟩

/-- Exact square completion with the entire remaining fluctuation norm. -/
lemma cost_split (L : E →ₗ[ℝ] F) (b : F) (m : E)
    (hm : L m = -L.range.starProjection b) (a : E) :
    ‖L a+b‖^2 = eliminated L b + ‖L (a-m)‖^2 := by
  have he : L a+b=residual L b+L (a-m) := by
    simp only [residual,map_sub,hm,sub_neg_eq_add]
    abel
  rw [he,norm_add_sq_real,residual_orthogonal]
  simp only [mul_zero,add_zero,eliminated]

/-- A minimizing lift cancels the retained row component for every fluctuation. -/
lemma compensated_rows (L : E →ₗ[ℝ] F) (b : F) (m : E)
    (hm : L m = -L.range.starProjection b) (a : E) (t : ℝ) :
    L (a+t • m)+t • b = L a+t • residual L b := by
  simp only [map_add,map_smul,hm,residual,smul_sub,smul_neg]
  abel

/-- The compensated quadratic cost has no mixed retained/fluctuation term. -/
lemma compensated_cost (L : E →ₗ[ℝ] F) (b : F) (m : E)
    (hm : L m = -L.range.starProjection b) (a : E) (t : ℝ) :
    ‖L (a+t • m)+t • b‖^2 = ‖L a‖^2+t^2*eliminated L b := by
  have hz : ⟪L a,residual L b⟫_ℝ = 0 := by
    rw [real_inner_comm]
    exact residual_orthogonal L b a
  rw [compensated_rows L b m hm,norm_add_sq_real,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,
    real_inner_smul_right,hz]
  simp only [mul_zero,add_zero,eliminated]

/-- A coercive noise row bounds the mass of any minimizing shift by the zero-shift trial cost. -/
lemma shift_mass_le (L : E →ₗ[ℝ] F) (b : F) (m : E)
    (hm : L m = -L.range.starProjection b) (mass : E → ℝ) (γ : ℝ)
    (hL : ∀ a, γ*mass a ≤ ‖L a‖^2) : γ*mass m ≤ ‖b‖^2 := by
  have hs := cost_split L b m hm (0 : E)
  simp only [map_zero,zero_add,zero_sub,map_neg,norm_neg] at hs
  exact (hL m).trans (by rw [hs]; exact le_add_of_nonneg_left (sq_nonneg _))

/-- Elimination cannot increase the value of any trial cost. -/
lemma eliminated_le (L : E →ₗ[ℝ] F) (b : F) (a : E) :
    eliminated L b ≤ ‖L a+b‖^2 := by
  obtain ⟨m,hm⟩ := exists_shift L b
  rw [cost_split L b m hm a]
  exact le_add_of_nonneg_right (sq_nonneg _)

/-- Any lower bound valid before elimination remains valid at the attained minimum. -/
lemma lower_eliminated (L : E →ₗ[ℝ] F) (b : F) {c : ℝ}
    (h : ∀ a : E,c ≤ ‖L a+b‖^2) : c ≤ eliminated L b := by
  obtain ⟨m,hm⟩ := exists_shift L b
  have hp := h m
  simpa [cost_split L b m hm m] using hp

section Integral
variable [MeasurableSpace E] [MeasurableAdd₂ E]

/-- Exact Gaussian integral factorization under an additive invariant measure. Positive normalization is a separate application requirement. -/
lemma integral_elimination (L : E →ₗ[ℝ] F) (b : F)
    (μ : Measure E) [μ.IsAddRightInvariant] :
    (∫ a : E, Real.exp (-‖L a+b‖^2/2) ∂μ) =
      Real.exp (-eliminated L b/2) * (∫ a : E, Real.exp (-‖L a‖^2/2) ∂μ) := by
  obtain ⟨m,hm⟩ := exists_shift L b
  have he (a : E) : Real.exp (-‖L a+b‖^2/2) =
      Real.exp (-eliminated L b/2) * Real.exp (-‖L (a-m)‖^2/2) := by
    rw [cost_split L b m hm a,←Real.exp_add]
    congr 1
    ring
  simp_rw [he]
  rw [integral_const_mul]
  congr 1
  simpa only [sub_eq_add_neg] using
    integral_add_right_eq_self (μ:=μ) (fun a : E => Real.exp (-‖L a‖^2/2)) (-m)

end Integral
end Mettapedia.Analysis.HilbertQuadraticElimination
