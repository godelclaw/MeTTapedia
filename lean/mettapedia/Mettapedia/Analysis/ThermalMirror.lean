import Mettapedia.Analysis.ThermalResponse

/-!
# A thermal response measured halfway around the time circle

For two slots A,B set D = A K B − B K A with K the square root of the
Gibbs density. Spatial reflection tests the difference of the two slot
orders in a different pairing. For commuting opposite sides this pairing
is the negative of the trace of the product of the two D's.

The sign is needed on the sum across a bisection. No individual sign is
required for two cells in different transverse positions. The last
estimate allows both a pairing error and an error in the square norm.
-/

set_option autoImplicit false
noncomputable section

namespace Mettapedia.Analysis.ThermalMirror

variable {R : Type*} [Ring R] [Algebra ℝ R] (τ : R →ₗ[ℝ] ℝ)
  (cyc : ∀ X Y, τ (X * Y) = τ (Y * X))

def change (K A B : R) : R := A * K * B - B * K * A

/-- Pair the readings at a common time before using K to pass to the other slot. -/
def slots (K A B C D : R) : ℝ := τ (K * (A * C) * K * (B * D))

def reflected (K A B C D : R) : ℝ :=
  slots τ K A B C D - slots τ K A B D C -
  slots τ K B A C D + slots τ K B A D C

include cyc

private theorem turn (K A B C D : R) (had : Commute A D) :
    τ (A * K * B * (C * K * D)) = slots τ K B A C D := by
  rw [slots, mul_assoc A, mul_assoc A, cyc A, mul_assoc (K * B),
    show C * K * D * A = C * K * (A * D) by rw [mul_assoc, ← had.eq]]
  simp only [mul_assoc]

theorem sign (K A B C D : R) (hac : Commute A C) (had : Commute A D)
    (hbc : Commute B C) (hbd : Commute B D) :
    τ (change K A B * change K C D) = -reflected τ K A B C D := by
  simp only [change, sub_mul, mul_sub, map_sub, turn τ cyc K A B C D had,
    turn τ cyc K A B D C hac, turn τ cyc K B A C D hbd, turn τ cyc K B A D C hbc,
    reflected]
  ring

variable {ι : Type*} (K : R) (A B : ι → R)

def block (s : Finset ι) : R := ∑ i ∈ s, change K (A i) (B i)

/-- The hypothesis on the reflected slots is aggregate reflection positivity. -/
theorem bisect (s t : Finset ι)
    (hc : ∀ i ∈ s, ∀ j ∈ t, Commute (A i) (A j) ∧ Commute (A i) (B j) ∧
      Commute (B i) (A j) ∧ Commute (B i) (B j))
    (hpos : 0 ≤ ∑ i ∈ s, ∑ j ∈ t, reflected τ K (A i) (B i) (A j) (B j)) :
    τ ((block K A B s + block K A B t) ^ 2) ≤
      τ ((block K A B s) ^ 2) + τ ((block K A B t) ^ 2) := by
  have h : τ (block K A B s * block K A B t) ≤ 0 := by
    have hn := neg_nonpos.mpr hpos
    refine le_trans ?_ hn
    simp only [block, Finset.sum_mul, map_sum, Finset.mul_sum, ← Finset.sum_neg_distrib]
    rw [Finset.sum_comm]
    apply Finset.sum_le_sum
    intro i hi
    apply Finset.sum_le_sum
    intro j hj
    obtain ⟨hac, had, hbc, hbd⟩ := hc i hi j hj
    exact (sign τ cyc _ _ _ _ _ hac had hbc hbd).le
  simp only [sq, add_mul, mul_add, map_add]
  linarith [cyc (block K A B t) (block K A B s)]


/-- Variance cost of the total observable. The thermal length is included in H. -/
theorem capacity {N L δ ε : ℝ} (hN : 0 < N) (D H : R)
    (hpair : N * (L - δ) ≤ -τ (D * H))
    (hD : τ (D ^ 2) ≤ 8 * N * (L + ε ^ 2))
    (hpos : 0 ≤ τ ((D + (8 : ℝ) • H) ^ 2)) :
    L ≤ 2 * δ + ε ^ 2 + 8 * τ (H ^ 2) / N := by
  simp only [sq, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, map_add,
    map_smul, smul_eq_mul, cyc H D] at hpos
  apply (mul_le_mul_iff_right₀ hN).mp
  rw [mul_add, mul_div_cancel₀ _ hN.ne', sq (a := H)]
  simp only [sq] at hD
  linarith

omit cyc

open ThermalResponse

section Matrix

variable {α : Type*} [Fintype α] [DecidableEq α]

local notation "M" => Matrix α α ℂ

/-- Multiply entries by a function of the energy difference in thermal units. -/
def filterMatrix (F : ℝ → ℝ) (q : α → ℝ) (X : M) : M :=
  Matrix.of fun i j => (F (q i - q j) : ℂ) * X i j

omit [DecidableEq α] [Fintype α] in
theorem skew {F : ℝ → ℝ} (hF : Function.Odd F) (q : α → ℝ)
    {X : M} (hX : star X = X) :
    star (filterMatrix F q X) = -filterMatrix F q X := by
  ext i j
  have hx : star (X j i) = X i j := by rw [← Matrix.star_apply, hX]
  simp only [Matrix.star_apply, filterMatrix, Matrix.of_apply, Matrix.neg_apply, star_mul,
    hx, Complex.star_def, Complex.conj_ofReal]
  rw [← neg_sub (q i) (q j), hF (q i - q j)]
  simp [mul_comm]

private theorem trace_pair (k q : α → ℝ) (X Y : M) :
    read (fun _ => 1) (X * energy k * Y * energy (fun i => q i * k i)) =
    ∑ i, ∑ j, k i * k j * q i * (X i j * Y j i).re := by
  simp only [ThermalResponse.read, LinearMap.coe_mk, AddHom.coe_mk, one_mul, energy, Matrix.mul_diagonal]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.mul_apply, Finset.sum_mul, Complex.re_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Matrix.mul_diagonal]
  rw [mul_right_comm (X i j)]
  simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
  ring

/-- Dropping the scalar part of the central insertion requires no trace normalization. -/
theorem match_filter (k q : α → ℝ) (F : ℝ → ℝ) (X : M) (hX : star X = X) :
    -read (fun _ => 1) (change (energy k) X (filterMatrix F q X) *
      energy (fun i => q i * k i)) =
    ∑ i, ∑ j, k i * k j * (q i - q j) * F (q i - q j) * Complex.normSq (X i j) := by
  rw [change, sub_mul, map_sub, neg_sub, trace_pair, trace_pair, Finset.sum_comm
      (s := Finset.univ) (t := Finset.univ)
      (f := fun i j => k i * k j * q i * (X i j * filterMatrix F q X j i).re)]
  simp only [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have hx : X j i = star (X i j) := by rw [← Matrix.star_apply, hX]
  rw [mul_comm (X j i), hx, filterMatrix, Matrix.of_apply, mul_assoc (↑(F (q i - q j)) : ℂ), Complex.star_def,
    Complex.mul_conj, ← Complex.ofReal_mul, Complex.ofReal_re]
  ring

def responseFilter (z : ℝ) : ℝ := z / Real.cosh (z / 2)

theorem odd : Function.Odd responseFilter := by
  intro z
  simp [responseFilter, neg_div]

private theorem balanced (x y c : ℝ) :
    let k := fun x => c * Real.exp (-x / 2)
    k x * k y * (x-y) * responseFilter (x-y) =
      (k x ^ 2 + k y ^ 2) / 2 * responseFilter (x-y) ^ 2 := by
  intro k
  have he : k x * k y * Real.cosh ((x-y)/2) = (k x ^ 2 + k y ^ 2) / 2 := by
    have hu : Real.exp (-x/2) * Real.exp (-y/2) * Real.exp ((x-y)/2) =
        Real.exp (-y/2) ^ 2 := by
      rw [← Real.exp_add, ← Real.exp_add, sq, ← Real.exp_add]
      congr 1
      ring
    have hv : Real.exp (-x/2) * Real.exp (-y/2) * Real.exp (-((x-y)/2)) =
        Real.exp (-x/2) ^ 2 := by
      rw [← Real.exp_add, ← Real.exp_add, sq, ← Real.exp_add]
      congr 1
      ring
    rw [Real.cosh_eq]
    dsimp [k]
    linear_combination c ^ 2 / 2 * hu + c ^ 2 / 2 * hv
  rw [← he, responseFilter]
  have h := (Real.cosh_pos ((x-y)/2)).ne'
  field_simp

/-- For q the energies in inverse-temperature units, the response is the squared
Hilbert--Schmidt norm of the filtered matrix times the square root of the weight.
An arbitrary common normalization c is allowed. -/
theorem match_square (q : α → ℝ) (c : ℝ) (X : M) (hX : star X = X) :
    let k := fun i => c * Real.exp (-q i / 2)
    let Y := filterMatrix responseFilter q X;
    -(read (fun _ => 1) (change (energy k) X Y * energy (fun i => q i * k i))) =
    ∑ i, ∑ j, Complex.normSq ((Y * energy k) i j) := by
  intro k Y
  rw [match_filter k q responseFilter X hX]
  let f (i j : α) := responseFilter (q i - q j) ^ 2 * Complex.normSq (X i j)
  have fs (i j : α) : f j i = f i j := by
    have hx : X j i = star (X i j) := by rw [← Matrix.star_apply, hX]
    unfold f
    rw [hx, Complex.star_def, Complex.normSq_conj, ← neg_sub (q i) (q j),
      odd (q i - q j), neg_sq]
  have hs : (∑ i, ∑ j, k i ^ 2 * f i j) = ∑ i, ∑ j, k j ^ 2 * f i j := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [fs]
  calc
    _ = ∑ i, ∑ j, (k i ^ 2 * f i j + k j ^ 2 * f i j) / 2 := by
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      dsimp [k, f]
      rw [balanced]
      ring
    _ = ∑ i, ∑ j, k j ^ 2 * f i j := by
      simp only [div_eq_mul_inv, ← Finset.sum_mul, Finset.sum_add_distrib, hs]
      ring
    _ = _ := by
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      unfold energy
      rw [Matrix.mul_diagonal]
      simp only [Y, filterMatrix, Matrix.of_apply, Complex.normSq_mul,
        Complex.normSq_ofReal, f]
      ring

end Matrix

end Mettapedia.Analysis.ThermalMirror
