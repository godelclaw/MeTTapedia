import Mettapedia.Analysis.GaugeVolume
import Mathlib.Analysis.Matrix.Normed
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Data.Matrix.ColumnRowPartitioned

/-!
# Gauge sections at small momentum

The transfer almost carries the lowest transverse mode into a
transverse mode. Its mismatch with the gauge row is quadratic in the
momentum, so the gauge correction on this block stays bounded. A
separate estimate suffices on the other modes. In the covariance the
two estimates pair with different inverse precisions.

The transpose is bilinear. Thus the formulas on real coordinates also
apply to complex continuations of those coordinates.
-/

set_option autoImplicit false
noncomputable section
open Matrix
open scoped Matrix.Norms.Frobenius

namespace Mettapedia.Analysis.GaugeVolume

variable {𝕜 : Type*} [RCLike 𝕜] {X Y G I L H : Type*}
    [Fintype X] [Fintype Y] [Fintype G] [Fintype I] [Fintype L] [Fintype H]

lemma trace_pair (A : Matrix X Y 𝕜) (B : Matrix Y X 𝕜) :
    ‖(A * B).trace‖ ≤ ‖A‖ * ‖B‖ := by
  have hh := nnnorm_inner_le_nnnorm (𝕜 := 𝕜)
    (WithLp.toLp 2 fun ij : X × Y => star (A ij.1 ij.2))
    (WithLp.toLp 2 fun ij : X × Y => B ij.2 ij.1)
  have he : ‖(A * B).trace‖₊ ≤ ‖A‖₊ * ‖B‖₊ := by
    rw [← frobenius_nnnorm_transpose B]
    simpa only [PiLp.toLp_apply, PiLp.inner_apply, RCLike.inner_apply', starRingEnd_apply,
      PiLp.nnnorm_eq_of_L2, star_star, nnnorm_star, NNReal.sqrt_eq_rpow, NNReal.rpow_two,
      Fintype.sum_prod_type, frobenius_nnnorm_def, trace, diag_apply, Matrix.mul_apply,
      transpose_apply, mul_comm] using hh
  exact he

/-- The anchor solve on a transverse input. Here `J` includes
the constant multiplier of the transfer, and `d` includes
the change of units of the incoming gauge row. -/
theorem transverse_anchor {w K : ℝ} (hw : 0 < w) (hK : 0 ≤ K)
    {d D : Matrix G Y 𝕜} {J T : Matrix Y X 𝕜} {C : Matrix G G 𝕜}
    (ht : d * J = 0) (hD : ‖D‖ ≤ K * w) (hd : ‖D - d‖ ≤ K * w ^ 2)
    (hJ : ‖J‖ ≤ K) (hT : ‖T - J‖ ≤ K * w) (hC : ‖C‖ ≤ K / w ^ 2) :
    ‖C * (D * T)‖ ≤ 2 * K ^ 3 := by
  have he : D * T = D * (T - J) + (D - d) * J := by
    rw [Matrix.mul_sub, Matrix.sub_mul, ht, sub_zero, sub_add_cancel]
  rw [he]
  refine (frobenius_norm_mul _ _).trans ?_
  refine (mul_le_mul hC ((norm_add_le _ _).trans (add_le_add
    ((frobenius_norm_mul _ _).trans (mul_le_mul hD hT (norm_nonneg _) (by positivity)))
    ((frobenius_norm_mul _ _).trans (mul_le_mul hd hJ (norm_nonneg _) (by positivity)))))
      (norm_nonneg _) (by positivity)).trans_eq ?_
  field_simp
  ring

lemma general_anchor {w K : ℝ} (hw : 0 < w) (hK : 0 ≤ K)
    {D : Matrix G Y 𝕜} {T : Matrix Y X 𝕜} {C : Matrix G G 𝕜}
    (hD : ‖D‖ ≤ K * w) (hT : ‖T‖ ≤ K) (hC : ‖C‖ ≤ K / w ^ 2) :
    ‖C * (D * T)‖ ≤ K ^ 3 / w := by
  refine (frobenius_norm_mul _ _).trans ?_
  refine (mul_le_mul hC ((frobenius_norm_mul _ _).trans
    (mul_le_mul hD hT (norm_nonneg _) (by positivity))) (norm_nonneg _) (by positivity)).trans_eq ?_
  field_simp

lemma reconstruct {K M : ℝ} (hK : 0 ≤ K) {P : Matrix I X 𝕜}
    {Z : Matrix I G 𝕜} {V : Matrix G X 𝕜} (hP : ‖P‖ ≤ K)
    (hZ : ‖Z‖ ≤ K) (hV : ‖V‖ ≤ M) :
    ‖P - Z * V‖ ≤ K + K * M :=
  (norm_sub_le _ _).trans (add_le_add hP
    ((frobenius_norm_mul _ _).trans (mul_le_mul hZ hV (norm_nonneg _) hK)))

/-- Separate covariance blocks in a section mixing both groups of coordinates. -/
theorem section_inverse [DecidableEq X] [DecidableEq L] [DecidableEq H]
    (e : (L ⊕ H) ≃ X) {R : Matrix X L 𝕜} {S : Matrix X H 𝕜}
    {M : Matrix X X 𝕜} {A U : Matrix L L 𝕜} {B V : Matrix H H 𝕜}
    (hd : (fromCols R S)ᵀ * M * (fromCols R S) = joint A B)
    (hu : A * U = 1) (hv : B * V = 1) :
    M⁻¹ = R * U * Rᵀ + S * V * Sᵀ := by
  have he : M * (fromCols R S * joint U V * (fromCols R S)ᵀ) = 1 := by
    rw [← Matrix.mul_assoc, (mul_eq_one_comm_of_equiv e.symm)]
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hd, joint, joint, fromBlocks_multiply]
    simp only [hu,hv,Matrix.zero_mul,Matrix.mul_zero,add_zero,zero_add,fromBlocks_one]
  rw [Matrix.inv_eq_right_inv he, joint, fromCols_mul_fromBlocks, transpose_fromCols,
    fromCols_mul_fromRows]
  simp

lemma sandwich (R : Matrix X L 𝕜) (U : Matrix L L 𝕜) :
    ‖R * U * Rᵀ‖ ≤ ‖R‖ * ‖U‖ * ‖R‖ := by
  refine (frobenius_norm_mul _ _).trans ?_
  rw [frobenius_norm_transpose]
  exact mul_le_mul_of_nonneg_right (frobenius_norm_mul _ _) (norm_nonneg _)

/-- Pairing the small-momentum block only with its bounded lift saves
two powers of momentum compared with the worst-case product bound. -/
theorem inverse_pole [DecidableEq X] {w K : ℝ} (hw : 0 < w) (hK : 0 ≤ K)
    {M : Matrix X X 𝕜} {R : Matrix X L 𝕜} {S : Matrix X H 𝕜}
    {U : Matrix L L 𝕜} {V : Matrix H H 𝕜}
    (hi : M⁻¹ = R * U * Rᵀ + S * V * Sᵀ)
    (hr : ‖R‖ ≤ K) (hs : ‖S‖ ≤ K / w) (hu : ‖U‖ ≤ K / w ^ 2) (hv : ‖V‖ ≤ K) :
    ‖M⁻¹‖ ≤ 2 * K ^ 3 / w ^ 2 := by
  rw [hi]
  refine ((norm_add_le _ _).trans (add_le_add (sandwich R U) (sandwich S V))).trans ?_
  calc
    _ ≤ K * (K / w ^ 2) * K + (K / w) * K * (K / w) := by gcongr
    _ = _ := by field_simp; ring

/-- The two cross terms and the gauge-gauge term, keeping the order of
the force matrix. `Z` is the adjusted variable and `V` its transverse part. -/
def forceForm (Z V : Matrix Y L 𝕜) (F : Matrix Y G 𝕜) (φ : Matrix G L 𝕜) :=
  Vᵀ * (F * φ) + (F * φ)ᵀ * Z

omit [Fintype L] in
/-- Split off the scalar order of the force without dividing by it. -/
theorem projection_error {Z V : Matrix Y L 𝕜} {F d : Matrix Y G 𝕜} {φ : Matrix G L 𝕜}
    {P A : Matrix Y Y 𝕜} {c : 𝕜}
    (hs : Aᵀ = A) (hz : Z = V + d * φ) (hp : P * Z = V) (hf : A * d = c • F) :
    Zᵀ * (A - Pᵀ * A * P) * Z = c • forceForm Z V F φ := by
  have he : Zᵀ * (Pᵀ * A * P) * Z = Vᵀ * A * V := by
    rw [Matrix.mul_assoc, Matrix.mul_assoc, hp, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      ← transpose_mul, hp]
  rw [Matrix.mul_sub, Matrix.sub_mul, he]
  have h₁ : Zᵀ * A = Vᵀ * A + c • (F * φ)ᵀ := by
    rw [hz, transpose_add, Matrix.add_mul]
    congr 1
    rw [← transpose_smul, ← Matrix.smul_mul, ← hf, Matrix.mul_assoc, transpose_mul A, hs]
  have h₂ : Vᵀ * A * Z = Vᵀ * A * V + c • (Vᵀ * (F * φ)) := by
    rw [hz, Matrix.mul_add]
    congr 1
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc A, hf, Matrix.smul_mul, Matrix.mul_smul]
  rw [h₁, Matrix.add_mul, h₂, Matrix.smul_mul, forceForm, smul_add]
  abel

lemma force_le {Z V : Matrix Y L 𝕜} {F : Matrix Y G 𝕜} {φ : Matrix G L 𝕜}
    {K R : ℝ} (hK : 0 ≤ K) (hR : 0 ≤ R)
    (hz : ‖Z‖ ≤ R) (hv : ‖V‖ ≤ R) (hf : ‖F‖ ≤ K) (hp : ‖φ‖ ≤ R) :
    ‖forceForm Z V F φ‖ ≤ 2 * K * R ^ 2 := by
  unfold forceForm
  refine ((norm_add_le _ _).trans (add_le_add
    (frobenius_norm_mul _ _) (frobenius_norm_mul _ _))).trans ?_
  rw [frobenius_norm_transpose, frobenius_norm_transpose]
  have h : ‖F * φ‖ ≤ K * R :=
    (frobenius_norm_mul _ _).trans (mul_le_mul hf hp (norm_nonneg _) hK)
  calc
    _ ≤ R * (K * R) + K * R * R := by gcongr
    _ = _ := by ring

/-- A trace in section coordinates expressed in the two covariance blocks.
Only the two diagonal restrictions of the inserted form occur. -/
theorem split_trace [DecidableEq X] {M : Matrix X X 𝕜} {R : Matrix X L 𝕜} {S : Matrix X H 𝕜}
    {U : Matrix L L 𝕜} {V : Matrix H H 𝕜}
    (hi : M⁻¹ = R * U * Rᵀ + S * V * Sᵀ)
    (B : Matrix Y X 𝕜) (A : Matrix Y Y 𝕜) :
    (M⁻¹ * (Bᵀ * A * B)).trace =
      (U * ((B * R)ᵀ * A * (B * R))).trace +
      (V * ((B * S)ᵀ * A * (B * S))).trace := by
  rw [hi, Matrix.add_mul, trace_add]
  simp only [transpose_mul, Matrix.mul_assoc]
  congr 1 <;> rw [trace_mul_comm] <;> simp only [Matrix.mul_assoc]

/-- The diagonal block singled out by a covariance. -/
theorem block_pole {Z V : Matrix Y L 𝕜} {F d : Matrix Y G 𝕜} {φ : Matrix G L 𝕜}
    {P A : Matrix Y Y 𝕜} {U : Matrix L L 𝕜} {c : 𝕜}
    {K R : ℝ} (hK : 0 ≤ K) (hR : 0 ≤ R)
    (hs : Aᵀ = A) (hz : Z = V + d * φ) (hp : P * Z = V) (hf : A * d = c • F)
    (hZ : ‖Z‖ ≤ R) (hV : ‖V‖ ≤ R) (hF : ‖F‖ ≤ K) (hφ : ‖φ‖ ≤ R) :
    ‖(U * (Zᵀ * (A - Pᵀ * A * P) * Z)).trace‖ ≤
      ‖U‖ * (‖c‖ * (2 * K * R ^ 2)) := by
  rw [projection_error hs hz hp hf]
  refine (trace_pair _ _).trans ?_
  rw [norm_smul]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (force_le hK hR hZ hV hF hφ) (norm_nonneg _)) (norm_nonneg _)

/-- The insertion in the inverse Hessian trace has at most a double
pole after removing the scalar force. No cancellation between the two
covariance blocks is required. -/
theorem force_pole [DecidableEq X] {w K : ℝ} (hw : 0 < w) (hK : 0 ≤ K)
    {M : Matrix X X 𝕜} {R : Matrix X L 𝕜} {S : Matrix X H 𝕜}
    {U : Matrix L L 𝕜} {V : Matrix H H 𝕜}
    (hi : M⁻¹ = R * U * Rᵀ + S * V * Sᵀ)
    (hu : ‖U‖ ≤ K / w ^ 2) (hv : ‖V‖ ≤ K)
    {B : Matrix Y X 𝕜} {A P : Matrix Y Y 𝕜} {d F : Matrix Y G 𝕜} {c : 𝕜}
    (hs : Aᵀ = A) (hf : A * d = c • F) (hF : ‖F‖ ≤ K)
    {J : Matrix Y L 𝕜} {J' : Matrix Y H 𝕜} {φ : Matrix G L 𝕜} {ψ : Matrix G H 𝕜}
    (hr : B * R = J + d * φ) (hpr : P * (B * R) = J)
    (hr' : B * S = J' + d * ψ) (hpr' : P * (B * S) = J')
    (hR : ‖B * R‖ ≤ K) (hJ : ‖J‖ ≤ K) (hφ : ‖φ‖ ≤ K)
    (hS : ‖B * S‖ ≤ K / w) (hJ' : ‖J'‖ ≤ K / w) (hψ : ‖ψ‖ ≤ K / w) :
    ‖(M⁻¹ * (Bᵀ * (A - Pᵀ * A * P) * B)).trace‖ ≤ 4 * K ^ 4 * ‖c‖ / w ^ 2 := by
  rw [split_trace hi]
  refine ((norm_add_le _ _).trans (add_le_add
    (block_pole hK hK hs hr hpr hf hR hJ hF hφ)
    (block_pole hK (div_nonneg hK hw.le) hs hr' hpr' hf hS hJ' hF hψ))).trans ?_
  calc
    _ ≤ K / w ^ 2 * (‖c‖ * (2 * K * K ^ 2)) +
        K * (‖c‖ * (2 * K * (K/w) ^ 2)) := by gcongr
    _ = _ := by field_simp; ring

end Mettapedia.Analysis.GaugeVolume
