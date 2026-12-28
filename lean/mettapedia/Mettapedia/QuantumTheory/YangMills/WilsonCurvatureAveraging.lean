import Mettapedia.QuantumTheory.YangMills.WilsonCycleResponse
import Mettapedia.ProbabilityTheory.GaussianBarycenters

/-!
# Response of invariant measurements under affine curvature lifts

The test at the first scale may only be measurable. After Gaussian
smoothing, a quadratic difference bound costs the square of a weighted
row sum at each affine step. Averaging over the four proper diagonal
rotations turns this into a bound relative to the zero field.
-/

open MeasureTheory
noncomputable section

namespace Mettapedia.QuantumTheory.YangMills.WilsonCurvatureAveraging

open Mettapedia.ProbabilityTheory SU2WilsonCoordinates
open WilsonCycleResponse (sum_piHalfTurn)

variable {I J : Type*} [Fintype I] [Fintype J]

/-- Supremum of the weighted color norms. -/
def size (w : I → ℝ) (x : I → Vector) : ℝ := ‖fun i => w i • x i‖

lemma size_turn (w : I → ℝ) (x : I → Vector) (i : Fin 3) :
    size w (piHalfTurn i x) = size w x := by
  have he : (fun j => w j • piHalfTurn i x j) = piHalfTurn i (fun j => w j • x j) := by
    ext1 j
    simp only [piHalfTurn_apply, map_smul]
  unfold size
  rw [he, norm_piHalfTurn]

theorem invariant {f : (I → Vector) → ℝ} {w : I → ℝ} {C : ℝ}
    (h : QuadraticDefect (size w) C f)
    (ht : ∀ i x, f (piHalfTurn i x) = f x) (x : I → Vector) :
    |f x - f 0| ≤ C * size w x ^ 2 := by
  let d : Option (Fin 3) → I → Vector := fun i =>
    i.elim x (fun j => piHalfTurn j x)
  let a (_ : Option (Fin 3)) := (4 : ℝ)⁻¹
  have ha : ∑ i, a i = 1 := by simp [a]
  have hz : ∑ i, a i • d i = 0 := by
    simp only [a, ← Finset.smul_sum, Fintype.sum_option, d, Option.elim_none, Option.elim_some,
      sum_piHalfTurn, add_neg_cancel, smul_zero]
  refine h.orbit ha (fun i => by unfold a; norm_num) hz x ?_ ?_
  · rintro (_|i)
    · rfl
    · exact ht i x
  · rintro (_|i)
    · rfl
    · exact size_turn w x i

/-- Scalar lift acting on all three color components. -/
def lift (A : I → J → ℝ) : (J → Vector) →ₗ[ℝ] (I → Vector) where
  toFun x i := ∑ j, A i j • x j
  map_add' x y := by ext1 i; simp [smul_add, Finset.sum_add_distrib]
  map_smul' c x := by
    ext1 i
    simp only [Pi.smul_apply, RingHom.id_apply, Finset.smul_sum]
    exact Finset.sum_congr rfl fun _ _ => smul_comm ..

theorem size_lift {w : I → ℝ} {v : J → ℝ} (hv : ∀ j, 0 < v j)
    {A : I → J → ℝ} {r : ℝ} (hr : 0 ≤ r)
    (ha : ∀ i, ∑ j, |w i * A i j| / v j ≤ r) (x : J → Vector) :
    size w (lift A x) ≤ r * size v x := by
  have hx : 0 ≤ size v x := norm_nonneg _
  apply (pi_norm_le_iff_of_nonneg (mul_nonneg hr hx)).2
  intro i
  change ‖w i • ∑ j, A i j • x j‖ ≤ _
  rw [Finset.smul_sum]
  refine (norm_sum_le _ _).trans ((le_trans ?_ (mul_le_mul_of_nonneg_right (ha i) hx)))
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun j _ => ?_
  have h := norm_le_pi_norm (fun j => v j • x j) j
  change ‖v j • x j‖ ≤ size v x at h
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (hv j)] at h
  rw [smul_smul, norm_smul, Real.norm_eq_abs, div_mul_eq_mul_div, le_div_iff₀ (hv j)]
  nlinarith [mul_le_mul_of_nonneg_left h (abs_nonneg (w i * A i j))]

section History

variable {ι : ℕ → Type*} [∀ i, Fintype (ι i)]
    (w : ∀ i, ι i → ℝ) (A : ∀ i, ι i → ι (i+1) → ℝ)
    {Ω : ℕ → Type*} [∀ i, MeasurableSpace (Ω i)]
    (ν : ∀ i, Measure (Ω i)) [∀ i, IsProbabilityMeasure (ν i)]
    (Y : ∀ i, Ω i → ι i → Vector)

/-- The normalized prediction with an arbitrary field-independent term
removed at each level. -/
def Evolves (f : ∀ i, (ι i → Vector) → ℝ) (c : ℕ → ℝ) : Prop :=
  ∀ i x, Integrable (fun ω => f i (lift (A i) x + Y i ω)) (ν i) ∧
    f (i+1) x = (∫ ω, f i (lift (A i) x + Y i ω) ∂ν i) - c i

theorem iterate {C r : ℝ} (hc : 0 ≤ C) (hr : 0 ≤ r)
    (hw : ∀ i j, 0 < w i j)
    (ha : ∀ i k, ∑ j, |w i k * A i k j| / w (i+1) j ≤ r)
    {f : ∀ i, (ι i → Vector) → ℝ} {c : ℕ → ℝ} (he : Evolves A ν Y f c)
    (h : QuadraticDefect (size (w 0)) C (f 0)) (i : ℕ) :
    QuadraticDefect (size (w i)) (C * (r^2)^i) (f i) := by
  induction i with
  | zero => simpa
  | succ i ih =>
    have ht (x : ι (i+1) → Vector) :
        size (w i) (lift (A i) x)^2 ≤ r^2 * size (w (i+1)) x^2 := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) (size_lift (hw _) hr (ha _) x) 2
    have hg : QuadraticDefect (size (w (i+1))) (C * (r^2)^i * r^2)
        (fun x => ∫ ω, f i (lift (A i) x + Y i ω) ∂ν i) :=
      ih.affine (by positivity) (lift (A i)) ht (ν := ν i)
        (Y i) (fun x => (he i x).1)
    rw [pow_succ, ← mul_assoc, funext (fun x => (he i x).2)]
    intro J _ v hw' hp' d hd x
    exact hg.sub_const (c i) hw' hp' (d := d) hd x

/-- A bounded measurable test smoothed on free Gaussian coordinates,
followed by any number of affine steps. Half-turn invariance is needed
only for the last prediction. -/
theorem gaussian_history {J : Type*} [Fintype J] [DecidableEq J]
    (μ : Measure ℝ) [μ.IsAddHaarMeasure] {H : Matrix J J ℝ} (hH : H.PosDef)
    (L : (ι 0 → Vector) →ₗ[ℝ] (J → ℝ)) {C r : ℝ} (hc : 0 ≤ C)
    (hL : ∀ x, 2 * GaussianSections.kinetic H (L x) ≤ C * size (w 0) x ^ 2)
    {φ : (J → ℝ) → ℝ} (hm : Measurable φ) {K : ℝ} (hb : ∀ x, |φ x| ≤ K)
    (hr : 0 ≤ r) (hw : ∀ i j, 0 < w i j)
    (ha : ∀ i k, ∑ j, |w i k * A i k j| / w (i+1) j ≤ r)
    {f : ∀ i, (ι i → Vector) → ℝ} {c : ℕ → ℝ} (he : Evolves A ν Y f c)
    (h₀ : ∀ x, f 0 x = GaussianSections.smooth μ H φ (L x))
    (i : ℕ) (ht : ∀ k x, f i (piHalfTurn k x) = f i x) (x : ι i → Vector) :
    |f i x - f i 0| ≤ K * C * (r^2)^i * size (w i) x ^ 2 := by
  have hk := (abs_nonneg _).trans (hb 0)
  have h : QuadraticDefect (size (w 0)) (K*C) (f 0) := by
    rw [funext h₀]
    exact QuadraticDefect.gaussian μ hH L hL hm hb
  exact invariant (iterate w A ν Y (mul_nonneg hk hc) hr hw ha he h i) ht x

end History

end Mettapedia.QuantumTheory.YangMills.WilsonCurvatureAveraging
