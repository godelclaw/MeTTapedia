import Mettapedia.QuantumTheory.YangMills.CouplingAnisotropy

/-!
# Quadratic correction to the scalar coordinate of the Wilson flow

Decompose a centered six-plane variation according to the exchange of
complementary planes. A different rate of decrease for these two parts
changes the coefficient needed to cancel each quadratic contribution.
We use the exact remainder for the function (x,a) ↦ x²/a and sum over a
finite schedule. The calculation of the angular trace and the estimates
on the generated interactions are separate.
-/

set_option autoImplicit false
noncomputable section

namespace Mettapedia.QuantumTheory.YangMills.CouplingDrift

open Finset

variable {ι 𝕜 : Type*} [Fintype ι] [NormedField 𝕜] [CharZero 𝕜]

/-- Quadratic coefficient obtained by taking the mean over the six plane probes. -/
def planeQuadratic (σ : Equiv.Perm ι) (x : ι → 𝕜) : 𝕜 :=
  ∑ i, x i * ((13 / 132) * x i + (1 / 66) * x (σ i) -
    (5 / 176) * ((∑ j, x j) - x i - x (σ i)))

/-- The non-Hermitian square agrees with the real square on the real slice. -/
def meanSquare (x : ι → 𝕜) : 𝕜 := (∑ i, (x i)^2) / 6

theorem planeQuadratic_centered (σ : Equiv.Perm ι) (x : ι → 𝕜) (hx : ∑ i, x i = 0) :
    planeQuadratic σ x = (1/2) * meanSquare (fun i => (x i - x (σ i))/2) +
      (45/44) * meanSquare (fun i => (x i + x (σ i))/2) := by
  have hz : ∑ i, ((x i)^2 - (x (σ i))^2) = 0 := by
    rw [sum_sub_distrib, Equiv.sum_comp σ (fun i => (x i)^2), sub_self]
  rw [planeQuadratic, meanSquare, meanSquare, ← add_zero (_ + _),
    ← mul_zero (67/1056 : 𝕜), ← hz]
  simp only [hx, div_eq_mul_inv, sum_mul, mul_sum, ← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  ring

/-- Remainder after removing the first variation in both coordinates. -/
def squareError (a b u x y r : 𝕜) : 𝕜 :=
  2 * x * r / a - x^2 * u / a^2 + (y - b*x/a)^2 / b

theorem square_step {a b d u ν x y r : 𝕜} (ha : a ≠ 0) (hb : b ≠ 0)
    (hu : b = a - d + u) (hr : y = (1 - ν*d/a)*x + r) :
    y^2 / b - x^2 / a = -(2*ν-1)*d*x^2/a^2 + squareError a b u x y r := by
  unfold squareError
  rw [show r = y - (1 - ν*d/a)*x by rw [hr]; ring,
    show u = b - a + d by rw [hu]; ring]
  field_simp
  ring

omit [CharZero 𝕜] in
theorem squareError_bound (a b u x y r : 𝕜) :
    ‖squareError a b u x y r‖ ≤
      ‖(2 : 𝕜)‖ * ‖x‖ * ‖r‖ / ‖a‖ + ‖x‖^2 * ‖u‖ / ‖a‖^2 +
      ‖y - b*x/a‖^2 / ‖b‖ := by
  unfold squareError
  refine (norm_add_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl |>.trans ?_)
  simp only [norm_div, norm_mul, norm_pow, le_refl]

/-- Subtract one squared amplitude per mode in units of the running scale. -/
def correctedScalar (w : ι → 𝕜) (a z : 𝕜) (x : ι → 𝕜) : 𝕜 :=
  z - ∑ i, w i * ((x i)^2 / a)

/-- Coefficients in a single thermal step, before summation along the flow. -/
def scalarLoss (w ν : ι → 𝕜) (a d : 𝕜) (x : ι → 𝕜) : 𝕜 :=
  ∑ i, w i * ((2 * ν i - 1) * d * (x i)^2 / a^2)

theorem correctedScalar_step (w ν : ι → 𝕜) {a b d u s t e : 𝕜} {x y r : ι → 𝕜}
    (ha : a ≠ 0) (hb : b ≠ 0) (hu : b = a - d + u)
    (hr : ∀ i, y i = (1 - ν i*d/a)*x i + r i)
    (he : t = s - scalarLoss w ν a d x + e) :
    correctedScalar w b t y - correctedScalar w a s x =
      e - ∑ i, w i * squareError a b u (x i) (y i) (r i) := by
  rw [correctedScalar, correctedScalar, he, scalarLoss]
  suffices h : (∑ i, w i * ((y i)^2 / b)) - ∑ i, w i * ((x i)^2 / a) =
      (∑ i, w i * squareError a b u (x i) (y i) (r i)) -
      ∑ i, w i * ((2 * ν i - 1) * d * (x i)^2 / a^2) by
    linear_combination -h
  rw [← sum_sub_distrib, ← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  rw [← mul_sub, square_step ha hb hu (hr i)]
  ring

/-- Uniform in the length of the schedule if the displayed costs are summable.
The scale decrement d is allowed to have either sign. -/
theorem correctedScalar_error (w ν : ι → 𝕜) (d : 𝕜)
    {n : ℕ} {a s u e : ℕ → 𝕜} {x r : ℕ → ι → 𝕜}
    (ha : ∀ j ≤ n, a j ≠ 0) (hu : ∀ j < n, a (j+1) = a j - d + u j)
    (hr : ∀ j < n, ∀ i, x (j+1) i = (1 - ν i*d/a j)*x j i + r j i)
    (he : ∀ j < n, s (j+1) = s j - scalarLoss w ν (a j) d (x j) + e j) :
    ‖correctedScalar w (a n) (s n) (x n) - correctedScalar w (a 0) (s 0) (x 0)
      - ∑ j ∈ range n, e j‖ ≤
      ∑ j ∈ range n, ∑ i, ‖w i‖ *
        ‖squareError (a j) (a (j+1)) (u j) (x j i) (x (j+1) i) (r j i)‖ := by
  let z (j : ℕ) := correctedScalar w (a j) (s j) (x j)
  change ‖z n - z 0 - _‖ ≤ _
  rw [← sum_range_sub z, ← sum_sub_distrib]
  refine (norm_sum_le _ _).trans (sum_le_sum ?_)
  intro j hj
  have hj' := mem_range.mp hj
  dsimp only [z]
  rw [correctedScalar_step w ν (ha j hj'.le) (ha _ hj') (hu _ hj') (hr _ hj')
      (he _ hj'), sub_right_comm, sub_self, zero_sub, norm_neg]
  simpa only [norm_mul] using norm_sum_le univ (fun i =>
    w i * squareError (a j) (a (j+1)) (u j) (x j i) (x (j+1) i) (r j i))

/-- The two summands carry the odd and even parts under plane exchange. -/
def planeModes (σ : Equiv.Perm ι) (x : ι → 𝕜) : ι ⊕ ι → 𝕜 :=
  Sum.elim (fun i => (x i - x (σ i))/2) (fun i => (x i + x (σ i))/2)

def planeRates : ι ⊕ ι → 𝕜 := Sum.elim (fun _ => 1) (fun _ => 18/11)

def planeWeights : ι ⊕ ι → 𝕜 := Sum.elim (fun _ => 1/12) (fun _ => 3/40)

theorem scalarLoss_planes (σ : Equiv.Perm ι) (x : ι → 𝕜) (hx : ∑ i, x i = 0)
    (a d : 𝕜) :
    scalarLoss planeWeights planeRates a d (planeModes σ x) =
      d * planeQuadratic σ x / a^2 := by
  rw [scalarLoss, Fintype.sum_sum_type, planeQuadratic_centered σ x hx]
  simp only [planeModes, planeRates, planeWeights, Sum.elim_inl, Sum.elim_inr,
    meanSquare, div_eq_mul_inv, mul_add, mul_sum, sum_mul, add_mul]
  congr 1 <;> apply sum_congr rfl <;> intros <;> ring

theorem correctedScalar_planes (σ : Equiv.Perm ι) (x : ι → 𝕜) (a z : 𝕜) :
    correctedScalar planeWeights a z (planeModes σ x) =
      z - ((1/2) * meanSquare (fun i => (x i - x (σ i))/2) +
        (9/20) * meanSquare (fun i => (x i + x (σ i))/2)) / a := by
  rw [correctedScalar, Fintype.sum_sum_type]
  simp only [planeModes, planeWeights, Sum.elim_inl, Sum.elim_inr,
    meanSquare, div_eq_mul_inv, mul_sum, sum_mul, add_mul]
  congr 2 <;> apply sum_congr rfl <;> intros <;> ring

end Mettapedia.QuantumTheory.YangMills.CouplingDrift
