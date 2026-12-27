import Mettapedia.Combinatorics.WitnessRigidity.LaminarMinorsRectangles

/-!
# The factorial bound for laminar variable rectangles

For polynomial minors divided by their common polynomial gcd, the
term count drops by a factorial of the number of constant relations.
One nonzero maximal minor suffices.
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.LaminarMinors
open Finset Matrix MvPolynomial PrimitiveRows MonomialChart
open scoped Classical

variable {r : ℕ} {σ K R I : Type*}

variable [Field K] [Fintype σ] {U : σ → Set (Cell r)}
  {g : Poly σ K} {p : Row r (Poly σ K)}

noncomputable def minor (A : ArrayM r (Poly σ K)) (j : Fin (r+1)) :=
  (A.submatrix id j.succAbove).det

noncomputable def signRow (p : Row r (Poly σ K)) (j : Fin (r+1)) := (-1)^j.val * p j

omit [Fintype σ] in
theorem sign_dvd (A : ArrayM r (Poly σ K)) (j : Fin (r+1)) :
    g ∣ cof A j ↔ g ∣ minor A j := by
  have inv : IsUnit ((-1 : Poly σ K)^j.val) := (isUnit_one.neg).pow _
  exact inv.dvd_mul_left

omit [Fintype σ] in
theorem signed_content {A : ArrayM r (Poly σ K)} (gp : Content (minor A) g) :
    Content (cof A) g :=
  ⟨fun i => (sign_dvd A i).mpr (gp.1 i),
   fun d div => gp.2 d fun i => (sign_dvd A i).mp (div i)⟩

omit [Fintype σ] in
theorem signed_quotient {A : ArrayM r (Poly σ K)}
    (eq : ∀ i, minor A i = g * p i) (j : Fin (r+1)) :
    cof A j = g * signRow p j := by
  change _ * minor A j = _
  rw [eq,signRow,mul_left_comm]

omit [Fintype σ] in
theorem nonzero {A : ArrayM r (Poly σ K)} (h : ∃ j, minor A j ≠ 0) : Full A := by
  obtain ⟨j,hj⟩ := h
  exact ⟨j,mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) hj⟩

omit [Fintype σ] in
theorem same_relations {A : ArrayM r (Poly σ K)} (big : Full A)
    (eq : ∀ i, minor A i = g * p i) (v : Row r K) :
    v ∈ relations A ↔ (C ∘ v) ⬝ᵥ signRow p = 0 := by
  obtain ⟨j,hj⟩ := big
  rw [signed_quotient eq] at hj
  have eq' : cof A = g • signRow p := funext (signed_quotient eq)
  change (C ∘ v) ⬝ᵥ cof A = 0 ↔ _
  rw [eq', dotProduct_smul, smul_eq_mul, mul_eq_zero]
  exact or_iff_right (left_ne_zero_of_mul hj)

/-- The dimension is computed on signed cofactors. Their common
factor need not be known to determine it. -/
theorem improved (lam : Laminar U) (rect : Rectangles U)
    (big : ∃ i, minor (board K U) i ≠ 0)
    (gp : Content (minor (board K U)) g) (eq : ∀ i, minor (board K U) i = g * p i)
    (j : Fin (r+1)) :
    (dimension (board K U)).factorial * (p j).support.card ≤ r.factorial := by
  have le := support_bound (nonzero big) (board_terms K U) (lam.forest.chart K)
    (rect.directions K) (lam.transfer K) (signed_content gp) (signed_quotient eq) j
  simpa only [signRow,signed_size] using le

theorem factorial_bound (lam : Laminar U) (rect : Rectangles U)
    (full_spark : ∀ i, minor (board K U) i ≠ 0)
    (gp : Content (minor (board K U)) g) (eq : ∀ i, minor (board K U) i = g * p i)
    (j : Fin (r+1)) : (p j).support.card ≤ r.factorial := by
  have le := improved lam rect ⟨j,full_spark j⟩ gp eq j
  exact (Nat.le_mul_of_pos_left _ (Nat.factorial_pos _)).trans le

theorem reduced_exists (lam : Laminar U) (rect : Rectangles U)
    (big : ∃ i, minor (board K U) i ≠ 0) :
    ∃ (g : Poly σ K) (p : Row r (Poly σ K)),
      Content (minor (board K U)) g ∧ Primitive p ∧
      (∀ i, minor (board K U) i = g * p i) ∧
      ∀ j, (dimension (board K U)).factorial * (p j).support.card ≤ r.factorial := by
  obtain ⟨d,hd⟩ := exists_content (minor (board K U))
  obtain ⟨q,eq,prim⟩ := hd.reduced big
  exact ⟨d,q,hd,prim,eq,improved lam rect big hd eq⟩

end Mettapedia.Combinatorics.WitnessRigidity.LaminarMinors
