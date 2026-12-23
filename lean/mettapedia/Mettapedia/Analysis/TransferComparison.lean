import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.InnerProductSpace.Spectrum

/-!
# Comparing transfer spectra from two quadratic measurements

A map between two sectors need not be an isometry. Compare both the
squared norm of an image and the target form on that image, using
two powers and three powers of the original transfer respectively.
The conclusion counts levels with multiplicities and uniform error
as the dimension of the tested subspace increases.
-/

set_option autoImplicit false
noncomputable section
open scoped RealInnerProductSpace
open Module

namespace Mettapedia.Analysis.TransferComparison

variable {H G : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [NormedAddCommGroup G] [InnerProductSpace ℝ G] {ι κ : Type*} [Fintype ι]

/-- The part orthogonal to the eigenvectors above the cutoff has small form. -/
theorem complement (T : G →ₗ[ℝ] G) (ht : T.IsSymmetric) (b : HilbertBasis κ ℝ G)
    {w : κ → ℝ} (he : ∀ i, T (b i) = w i • b i)
    {t : ℝ} (x : G) (hx : ∀ i, t < w i → ⟪b i, x⟫ = 0) :
    ⟪x, T x⟫ ≤ t * ‖x‖^2 := by
  rw [← real_inner_self_eq_norm_sq]
  refine hasSum_le ?_ (b.hasSum_inner_mul_inner x (T x))
    ((b.hasSum_inner_mul_inner x x).mul_left t)
  intro i
  rw [← ht, he, real_inner_smul_left, real_inner_comm x (b i)]
  rcases le_or_gt (w i) t with h|h
  · rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_right h (mul_self_nonneg _)
  · simp [← real_inner_comm x (b i), hx i h]

/-- Min--max with an explicit target eigenbasis. The source has finite
dimension, and the target may have arbitrarily many zero eigenvalues. -/
theorem count (T : G →ₗ[ℝ] G) (ht : T.IsSymmetric) (b : HilbertBasis κ ℝ G)
    {w : κ → ℝ} (he : ∀ i, T (b i) = w i • b i) {t : ℝ}
    (S : H →ₗ[ℝ] G) {v : ι → H} (hv : Orthonormal ℝ v)
    (hs : ∀ x ∈ Submodule.span ℝ (Set.range v), x ≠ 0 → t * ‖S x‖^2 < ⟪S x, T (S x)⟫) :
    Nonempty (ι ↪ {i // t < w i}) := by
  classical
  let L := Submodule.span ℝ (Set.range v)
  let J := {i // t < w i}
  cases finite_or_infinite J with
  | inr h =>
    let e : Fin (Fintype.card ι) ↪ ℕ := ⟨Fin.val, Fin.val_injective⟩
    exact ⟨(Fintype.equivFin ι).toEmbedding.trans (e.trans (Infinite.natEmbedding J))⟩
  | inl h =>
    let := Fintype.ofFinite J
    let C : L →ₗ[ℝ] (J → ℝ) :=
      LinearMap.pi fun i => (innerₗ G (b i.val)).comp (S.comp L.subtype)
    have hi : Function.Injective C := by
      rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
      intro x hx
      have hh (i : κ) (hi : t < w i) : ⟪b i, S x.val⟫ = 0 := congrFun hx ⟨i,hi⟩
      apply Subtype.ext
      by_contra hn
      exact (hs x.val x.property hn).not_ge (complement T ht b he _ hh)
    have hdim := LinearMap.finrank_le_finrank_of_injective hi
    rw [finrank_pi, show finrank ℝ L = Fintype.card ι from finrank_span_eq_card
      hv.linearIndependent] at hdim
    exact Function.Embedding.nonempty_of_card_le hdim

theorem lower (A : H →ₗ[ℝ] H) {v : ι → H} (hv : Orthonormal ℝ v)
    {u : ι → ℝ} (he : ∀ i, A (v i) = u i • v i)
    {r : ℝ} (hr : ∀ i, r ≤ u i)
    {x : H} (hx : x ∈ Submodule.span ℝ (Set.range v)) :
    r * ‖x‖^2 ≤ ⟪x, A x⟫ := by
  obtain ⟨c,rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hx
  simp only [← real_inner_self_eq_norm_sq, map_sum, map_smul, he, smul_smul,
    hv.inner_sum, starRingEnd_apply, star_trivial, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  convert! mul_le_mul_of_nonneg_right (hr i) (mul_self_nonneg (c i)) using 1
  ring

/-- Multiplicity comparison with separate costs for the two measurements.
The gap between cutoffs pays the errors only once, regardless of rank. -/
theorem compare (A : H →ₗ[ℝ] H) (T : G →ₗ[ℝ] G) (ht : T.IsSymmetric)
    (b : HilbertBasis κ ℝ G) {w : κ → ℝ} (hb : ∀ i, T (b i) = w i • b i)
    (S : H →ₗ[ℝ] G) {v : ι → H} (hv : Orthonormal ℝ v)
    {u : ι → ℝ} (he : ∀ i, A (v i) = u i • v i)
    {r t ε δ : ℝ} (hr : ∀ i, r ≤ u i) (hp : 0 ≤ r) (hlt : t < r)
    (hcost : r * ε + δ < (r - t) * (r^2 - ε))
    (h₀ : ∀ x ∈ Submodule.span ℝ (Set.range v), |‖S x‖^2 - ‖A x‖^2| ≤ ε * ‖x‖^2)
    (h₁ : ∀ x ∈ Submodule.span ℝ (Set.range v),
      ⟪A x, A (A x)⟫ - ⟪S x, T (S x)⟫ ≤ δ * ‖x‖^2) :
    Nonempty (ι ↪ {i // t < w i}) := by
  refine count T ht b hb S hv ?_
  intro x hx hn
  have ha : A x ∈ Submodule.span ℝ (Set.range v) := by
    obtain ⟨c,rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hx
    apply (Submodule.mem_span_range_iff_exists_fun ℝ).mpr
    exact ⟨fun i => c i * u i, by simp only [map_sum, map_smul, he, smul_smul]⟩
  have hpos := norm_pos_iff.mpr hn
  have hl : r * ‖x‖ ≤ ‖A x‖ := by
    apply le_of_mul_le_mul_left _ hpos
    have h := (lower A hv he hr hx).trans (real_inner_le_norm x (A x))
    linarith
  have hsq := pow_le_pow_left₀ (mul_nonneg hp hpos.le) hl 2
  rw [mul_pow] at hsq
  have hbound : (r^2 - ε) * ‖x‖^2 ≤ ‖S x‖^2 := by
    linarith only [hsq, (abs_le.mp (h₀ x hx)).1]
  have hrem : (r * ε + δ) * ‖x‖^2 < (r - t) * ‖S x‖^2 :=
    (mul_lt_mul_of_pos_right hcost (pow_pos hpos 2)).trans_le
      (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hbound (sub_nonneg.mpr hlt.le))
  have hdown := mul_le_mul_of_nonneg_left (abs_le.mp (h₀ x hx)).2 hp
  linarith only [hdown, hrem, lower A hv he hr ha, h₁ x hx]

end Mettapedia.Analysis.TransferComparison
