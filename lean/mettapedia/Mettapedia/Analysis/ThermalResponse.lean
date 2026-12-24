import Mathlib.Algebra.QuadraticDiscriminant
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Energy variance from local energy transfers

For a thermal expectation ω, suppose ω(Y L) = ω(L X) for every test L.
The centered quantity Y X* − X* X then pairs with L by a commutator.
Its variance can be estimated from the spatial sum of the commutators,
even when the two terms separately have long-range correlations.

The first estimate is for a real functional on a star algebra. The
matrix application uses the real part of a complex Gibbs expectation.
-/

set_option autoImplicit false
noncomputable section

namespace Mettapedia.Analysis.ThermalResponse

section Algebra

variable {R : Type*} [Ring R] [StarRing R] [Algebra ℝ R] [StarModule ℝ R]
  {ω : R →ₗ[ℝ] ℝ}

def defect (X Y : R) : R := Y * star X - star X * X

omit [StarModule ℝ R] in
theorem balance {X Y : R} (h : ∀ L, ω (Y * L) = ω (L * X)) (L : R) :
    ω (defect X Y * L) = ω (star X * (L * X - X * L)) := by
  rw [defect, sub_mul, map_sub, mul_assoc, h, mul_assoc, mul_assoc, mul_sub, map_sub]

omit [StarModule ℝ R] in
theorem centered {X Y : R} (h : ∀ L, ω (Y * L) = ω (L * X)) :
    ω (defect X Y) = 0 := by
  rw [defect, map_sub, h, sub_self]

theorem square_le (hpos : ∀ D, 0 ≤ ω (D * star D))
    (hs : ∀ D, ω (star D) = ω D) (D H : R) (hH : star H = H) :
    ω (D * H) ^ 2 ≤ ω (D * star D) * ω (H * H) := by
  have he : ω (H * star D) = ω (D * H) := by
    simpa [star_mul, hH] using hs (D * H)
  have h (x : ℝ) :
      0 ≤ ω (H * H) * (x * x) + 2 * ω (D * H) * x + ω (D * star D) := by
    have hh := hpos (D + x • H)
    simp only [star_add, star_smul, star_trivial, hH, add_mul, mul_add, smul_mul_assoc,
      mul_smul_comm, map_add, map_smul, smul_eq_mul, he] at hh
    linarith
  have h' := discrim_le_zero h
  unfold discrim at h'
  linarith

variable {ι : Type*}

/-- Sum over a finite array. The budget measures only signed commutators. -/
theorem transfers (hpos : ∀ D, 0 ≤ ω (D * star D)) (hs : ∀ D, ω (star D) = ω D)
    (H : R) (hH : star H = H) (s : Finset ι) (X Y : ι → R)
    (hk : ∀ i ∈ s, ∀ L, ω (Y i * L) = ω (L * X i))
    {K : ℝ} (hK : ∀ i ∈ s, (∑ j ∈ s, ω (star (X i) *
      (star (defect (X j) (Y j)) * X i - X i * star (defect (X j) (Y j))))) ≤ K) :
    (∑ i ∈ s, ω (star (X i) * (H * X i - X i * H))) ^ 2 ≤
      s.card * K * ω (H * H) := by
  let D i := defect (X i) (Y i)
  have a : (∑ i ∈ s, ω (star (X i) * (H * X i - X i * H))) =
      ω ((∑ i ∈ s, D i) * H) := by
    rw [Finset.sum_mul, map_sum]
    exact Finset.sum_congr rfl fun i hi => (balance (hk i hi) H).symm
  rw [a]
  refine (square_le hpos hs _ H hH).trans (mul_le_mul_of_nonneg_right ?_
    (by simpa [hH] using hpos H))
  rw [star_sum, Finset.sum_mul, map_sum]
  refine (Finset.sum_le_sum (g := fun _ => K) fun i hi => ?_).trans_eq
    (by simp)
  rw [Finset.mul_sum, map_sum]
  exact (Finset.sum_congr rfl fun j _ => balance (hk i hi) (star (D j))).le.trans (hK i hi)

end Algebra

section Matrix

variable {α : Type*} [Fintype α] [DecidableEq α]

local notation "M" => Matrix α α ℂ

def energy (E : α → ℝ) : M := Matrix.diagonal fun i => (E i : ℂ)

omit [Fintype α] in
theorem energy_star (E : α → ℝ) : star (energy E) = energy E := by
  ext i j
  by_cases e : i = j
  · subst j
    simp [Matrix.star_apply, energy]
  · simp [Matrix.star_apply, energy, Matrix.diagonal_apply_ne _ e,
      Matrix.diagonal_apply_ne _ (Ne.symm e)]

def read (w : α → ℝ) : M →ₗ[ℝ] ℝ where
  toFun X := ∑ i, w i * (X i i).re
  map_add' X Y := by simp [mul_add, Finset.sum_add_distrib]
  map_smul' t X := by
    simp only [RingHom.id_apply, smul_eq_mul, Matrix.smul_apply, Complex.smul_re, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => mul_left_comm _ _ _

omit [DecidableEq α] in
theorem read_star (w : α → ℝ) (X : M) : read w (star X) = read w X := by
  simp [read, Matrix.star_apply]

omit [DecidableEq α] in
theorem read_nonneg {w : α → ℝ} (hw : ∀ i, 0 ≤ w i) (X : M) :
    0 ≤ read w (X * star X) := by
  refine Finset.sum_nonneg fun i _ => mul_nonneg (hw i) ?_
  rw [Matrix.mul_apply, Complex.re_sum]
  refine Finset.sum_nonneg fun j _ => ?_
  rw [Matrix.star_apply, Complex.star_def, Complex.mul_conj, Complex.ofReal_re]
  exact Complex.normSq_nonneg _

def tilted (E : α → ℝ) (h : ℝ) (X : M) : M :=
  Matrix.of fun i j => (Real.exp (h * (E i - E j)) : ℂ) * X i j

def weight (E : α → ℝ) (h : ℝ) (i : α) : ℝ :=
  Real.exp (-h * E i) / ∑ j, Real.exp (-h * E j)

omit [DecidableEq α] in
theorem weight_nonneg (E : α → ℝ) (h : ℝ) (i : α) : 0 ≤ weight E h i :=
  div_nonneg (Real.exp_pos _).le (Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le)

omit [DecidableEq α] in
theorem weight_tilt (E : α → ℝ) (h : ℝ) (X L : M) :
    read (weight E h) (tilted E h X * L) = read (weight E h) (L * X) := by
  let w := weight E h
  have hw (i j) : w i * Real.exp (h * (E i - E j)) = w j := by
    dsimp [w, weight]
    rw [div_mul_eq_mul_div, ← Real.exp_add, show -h * E i + h * (E i - E j) = -h * E j by ring]
  simp only [read, LinearMap.coe_mk, AddHom.coe_mk, Matrix.mul_apply, Complex.re_sum,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  change w j * ((Real.exp (h * (E j - E i)) : ℂ) * X j i * L i j).re =
    w i * (L i j * X j i).re
  rw [mul_assoc, Complex.re_ofReal_mul, ← mul_assoc, hw, mul_comm (X j i)]

/-- Lower support of the energy transfer, allowing arbitrary degeneracies. -/
theorem gain (E : α → ℝ) (X : M) {a : ℝ} (hX : ∀ i j, X i j ≠ 0 → a ≤ E i - E j)
    {w : α → ℝ} (hw : ∀ i, 0 ≤ w i) :
    a * read w (star X * X) ≤ read w (star X * (energy E * X - X * energy E)) := by
  simp only [read, LinearMap.coe_mk, AddHom.coe_mk, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ (hw j)
  rw [Matrix.mul_apply, Matrix.mul_apply, Complex.re_sum, Complex.re_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Matrix.star_apply, Matrix.sub_apply, energy, Matrix.diagonal_mul, Matrix.mul_diagonal,
    mul_comm (X i j) (↑(E j)), ← sub_mul, ← Complex.ofReal_sub, mul_left_comm,
    Complex.re_ofReal_mul]
  by_cases e : X i j = 0
  · simp [e]
  apply mul_le_mul_of_nonneg_right (hX i j e)
  rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.ofReal_re]
  exact Complex.normSq_nonneg _

variable {ι : Type*}

/-- For each source, bound the sum of its signed pairings in the array.
The conclusion measures transfers against variance at the given centering. -/
theorem capacity (E : α → ℝ) (h c : ℝ) (s : Finset ι) (X : ι → M)
    {a : ℝ} (ha : 0 ≤ a)
    (hX : ∀ i ∈ s, ∀ k j, X i k j ≠ 0 → a ≤ E k - E j)
    {K : ℝ} (hK : ∀ i ∈ s, ∑ j ∈ s, read (weight E h) (star (X i) *
      (star (defect (X j) (tilted E h (X j))) * X i -
        X i * star (defect (X j) (tilted E h (X j))))) ≤ K) :
    (a * ∑ i ∈ s, read (weight E h) (star (X i) * X i)) ^ 2 ≤
      s.card * K * ∑ j, weight E h j * (E j - c) ^ 2 := by
  let G := fun j => E j - c
  have hc : read (weight E h) (energy G * energy G) =
      ∑ j, weight E h j * (E j - c) ^ 2 := by
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [energy, Matrix.diagonal_mul, Matrix.diagonal_apply_eq, ← Complex.ofReal_mul,
      Complex.ofReal_re, sq]
  rw [← hc]
  have hw := weight_nonneg E h
  refine le_trans ?_ (transfers (read_nonneg hw) (read_star _) (energy G) (energy_star _)
    s X (fun i => tilted E h (X i)) (fun i _ => weight_tilt E h (X i)) hK)
  apply pow_le_pow_left₀
  · refine mul_nonneg ha (Finset.sum_nonneg fun i _ => ?_)
    simpa using read_nonneg hw (star (X i))
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun i hi => gain G (X i)
    (fun k j e => by simpa [G] using hX i hi k j e) hw

end Matrix

end Mettapedia.Analysis.ThermalResponse
