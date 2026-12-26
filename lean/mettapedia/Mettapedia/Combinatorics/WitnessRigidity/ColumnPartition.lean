import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.FreeModule.StrongRankCondition
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.FinCases

/-!
# Rank through a shared index and through rank-one column classes

The shared-index bound needs neither a field nor a limit on the size of
a column class. The exception for the zero ring is recorded explicitly,
using the convention for the rank of a matrix over a subsingleton ring.
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.ColumnPartition
open Matrix Finset

variable {R A B I : Type*}

section Factor
variable [CommSemiring R] [Fintype I]

/-- Every term is an outer product. The coefficients on the two sides
may have arbitrary shared structure within each side. -/
theorem sum_outer (u : I → A → R) (v : I → B → R) :
    (∑ i, vecMulVec (u i) (v i)) =
      of (fun a i => u i a) * of (fun i b => v i b) := by
  ext a b
  simp [Matrix.sum_apply, vecMulVec, Matrix.mul_apply]

theorem shared_bound [StrongRankCondition R] [Fintype B] (u : I → A → R) (v : I → B → R) :
    (∑ i, vecMulVec (u i) (v i)).rank ≤ Fintype.card I := by
  rw [sum_outer]
  exact (rank_mul_le_left _ _).trans (rank_le_card_width _)

/-- Even arbitrary local functions of the left and right vectors must
give a factorization when their paired sum realizes a bilinear form.
Evaluation on coordinate vectors already suffices. -/
theorem bilinear_bound [StrongRankCondition R] [Fintype A] [Fintype B]
    (M : Matrix A B R) (u : I → (A → R) → R) (v : I → (B → R) → R)
    (h : ∀ x y, ∑ a, ∑ b, x a * M a b * y b = ∑ i, u i x * v i y) :
    M.rank ≤ Fintype.card I := by
  classical
  let e (a : A) (a' : A) : R := if a = a' then 1 else 0
  let f (b : B) (b' : B) : R := if b = b' then 1 else 0
  have eq : M = ∑ i, vecMulVec (fun a => u i (e a)) (fun b => v i (f b)) := by
    ext a b
    simpa [e, f, ite_mul, mul_ite, Matrix.sum_apply, vecMulVec] using h (e a) (f b)
  rw [eq]
  exact shared_bound _ _

variable [DecidableEq I]

/-- Each column is either zero or charged to one of the shared states. -/
theorem decompose (M : Matrix A B R) (g : B → Option I)
    (u : I → A → R) (v : B → R)
    (entry : ∀ a b, M a b = (g b).elim 0 (fun i => u i a * v b)) :
    M = ∑ i, vecMulVec (u i) (fun b => if g b = some i then v b else 0) := by
  rw [sum_outer]
  ext a b
  rw [entry, Matrix.mul_apply]
  cases e : g b with
  | none => simp [e]
  | some i => simp [e, mul_ite]

theorem class_bound [StrongRankCondition R] [Fintype B] (M : Matrix A B R)
    (g : B → Option I) (u : I → A → R) (v : B → R)
    (entry : ∀ a b, M a b = (g b).elim 0 (fun i => u i a * v b)) :
    M.rank ≤ Fintype.card I := by
  rw [decompose M g u v entry]
  exact shared_bound _ _

end Factor

variable {m n k t p : ℕ}

/-- The bounded rank-one column partition predicate. The group label
`none` denotes a column identically zero. -/
def RP (p m n : ℕ) (M : Matrix (Fin m) (Fin n) (ZMod p)) (k t : ℕ) :=
  ∃ (g : Fin n → Option (Fin t)) (u : Fin t → Fin m → ZMod p) (v : Fin n → ZMod p),
    (∀ i, (univ.filter (fun j => g j = some i)).card ≤ k) ∧
    ∀ r j, M r j = (g j).elim 0 (fun i => u i r * v j)

theorem nontrivial_bound (hp : p ≠ 1) {M : Matrix (Fin m) (Fin n) (ZMod p)}
    (h : RP p m n M k t) : M.rank ≤ t := by
  let _ : Nontrivial (ZMod p) := ZMod.nontrivial_iff.mpr hp
  obtain ⟨g, u, v, _, entry⟩ := h
  simpa using class_bound M g u v entry

theorem prime_bound (p : ℕ) [hp : Fact p.Prime] (m n : ℕ)
    (M : Matrix (Fin m) (Fin n) (ZMod p)) (k t : ℕ) :
    RP p m n M k t → M.rank ≤ t :=
  nontrivial_bound hp.out.ne_one

/-- Sharp form, including modulus zero, modulus one and empty partitions. -/
theorem exact_bound {M : Matrix (Fin m) (Fin n) (ZMod p)} (h : RP p m n M k t) :
    M.rank ≤ t ↔ p ≠ 1 ∨ t ≠ 0 := by
  by_cases hp : p = 1
  · subst p
    have : Subsingleton (ZMod 1) := not_nontrivial_iff_subsingleton.mp
      (fun h => (ZMod.nontrivial_iff.mp h) rfl)
    rw [Matrix.rank_subsingleton]
    omega
  · exact iff_of_true (nontrivial_bound hp h) (.inl hp)

theorem empty_counterexample :
    RP 1 1 1 0 0 0 ∧ ¬ (0 : Matrix (Fin 1) (Fin 1) (ZMod 1)).rank ≤ 0 := by
  have h : RP 1 1 1 0 0 0 :=
    ⟨fun _ => none, Fin.elim0, fun _ => 0, fun i => Fin.elim0 i, fun _ _ => rfl⟩
  exact ⟨h, fun le => by simpa using (exact_bound h).mp le⟩

/-- The second row is twice the first, including its zero coordinate. -/
theorem triple_rank :
    (!![(1 : ZMod 3), 2, 0; 2, 1, 0]).rank = 1 := by
  let M := !![(1 : ZMod 3), 2, 0; 2, 1, 0]
  have entry : ∀ r j, M r j = (some (0 : Fin 1)).elim 0
      (fun _ => ![1,2] r * ![1,2,0] j) := by
    intro r j
    fin_cases r <;> fin_cases j <;> decide
  have up := class_bound M (fun _ => some (0 : Fin 1)) (fun _ => ![1,2]) ![1,2,0] entry
  have low := rank_submatrix_le M (fun _ : Fin 1 => 0) (fun _ : Fin 1 => 0)
  have e : M.submatrix (fun _ : Fin 1 => 0) (fun _ : Fin 1 => 0) = 1 := by
    ext i j
    fin_cases i
    fin_cases j
    decide
  rw [e, rank_one, Fintype.card_fin] at low
  exact le_antisymm (by simpa using up) low

theorem triple_partition :
    RP 3 2 3 (!![(1 : ZMod 3), 2, 0; 2, 1, 0]) 1 2 ∧
    RP 3 2 3 (!![(1 : ZMod 3), 2, 0; 2, 1, 0]) 2 1 := by
  constructor
  · refine ⟨![some 0, some 1, none], ![![1,2], ![2,1]], fun _ => 1, ?_, ?_⟩
    · intro i
      fin_cases i <;> decide
    · intro r j
      fin_cases r <;> fin_cases j <;> decide
  · refine ⟨![some 0, some 0, none], fun _ => ![1,2], ![1,2,0], ?_, ?_⟩
    · intro i
      fin_cases i
      decide
    · intro r j
      fin_cases r <;> fin_cases j <;> decide

/-- Changing just the second entry of the second row gives a tight example. -/
theorem tight_triple :
    let M := !![(1 : ZMod 3), 2, 0; 2, 2, 0]
    RP 3 2 3 M 1 2 ∧ M.rank = 2 := by
  intro M
  let _ : Fact (Nat.Prime 3) := ⟨by decide⟩
  have h : RP 3 2 3 M 1 2 := by
    refine ⟨![some 0, some 1, none], ![![1,2], ![2,2]], fun _ => 1, ?_, ?_⟩
    · intro i
      fin_cases i <;> decide
    · intro r j
      fin_cases r <;> fin_cases j <;> decide
  let col : Fin 2 → Fin 3 := ![0,1]
  have det : (M.submatrix id col).det ≠ 0 := by
    rw [Matrix.det_fin_two]
    decide
  have low := rank_submatrix_le M id col
  rw [rank_of_det_ne_zero det, Fintype.card_fin] at low
  exact ⟨h, le_antisymm (nontrivial_bound (by decide) h) low⟩

end Mettapedia.Combinatorics.WitnessRigidity.ColumnPartition
