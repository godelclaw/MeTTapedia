import Mettapedia.Combinatorics.WitnessRigidity.LaurentLower

/-!
# Sharp examples for the rank-three partition theorem

The five-row exponents are due to Misha-QED. Emenowicz gave the
six permutations of the exponents -1, 0, 1. We shift each of those
last three columns by one. Both examples appeared on OpenGoat,
question 090e8dd2f86c. The same frequency bound checks both.
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.Laurent
open Matrix Submodule

section
variable {K R : Type*} [Field K] [Finite R]

theorem equation_bound (A : Matrix R (Fin 4) K) (a b : K)
    (h : ∀ r, a * A r 0 + b * A r 1 + b * A r 2 + A r 3 = 0) : A.rank ≤ 3 := by
  let f : (Fin 4 → K) →ₗ[K] K :=
    a • LinearMap.proj 0 + b • LinearMap.proj 1 + b • LinearMap.proj 2 + LinearMap.proj 3
  have inside : span K (Set.range A.row) ≤ LinearMap.ker f := by
    apply span_le.mpr
    rintro _ ⟨r,rfl⟩
    exact LinearMap.mem_ker.mpr (h r)
  have strict : LinearMap.ker f ≠ ⊤ := by
    intro eq
    have mem : ![0,0,0,1] ∈ LinearMap.ker f := eq.symm ▸ Submodule.mem_top
    have nz : (1 : K) = 0 := by
      simpa [f] using LinearMap.mem_ker.mp mem
    exact one_ne_zero nz
  have lt := finrank_lt strict
  rw [Module.finrank_pi, Fintype.card_fin] at lt
  rw [rank_eq_finrank_span_row]
  exact (Submodule.finrank_mono inside).trans (Nat.le_of_lt_succ lt)

end

namespace Sharp

def five : Fin 5 → Fin 4 → ℕ :=
  ![![0,3,1,4], ![0,1,3,4], ![0,2,4,8], ![0,4,2,8], ![0,3,2,6]]

def six : Fin 6 → Fin 4 → ℕ :=
  ![![0,0,1,2], ![0,0,2,1], ![0,1,0,2], ![0,1,2,0], ![0,2,0,1], ![0,2,1,0]]

def exps {n : ℕ} (a : Fin n → Fin 4 → ℕ) (r : Fin n) (i : Fin 4) : ℤ := a r i

theorem powers (n : ℕ) : term (n : ℤ) = term (1 : ℤ) ^ n := by
  induction n with
  | zero => simp [term, X_zero]
  | succ n ih => rw [Nat.cast_succ, term_add, ih, pow_succ]

theorem five_le : (matrix (exps five)).rank ≤ 3 := by
  let x := term (1 : ℤ)
  apply equation_bound _ (x^5 * (1+x+x^2)) (-(x^3 * (1+x)))
  intro r
  simp only [matrix, of_apply, exps, powers]
  fin_cases r <;> simp [five, x] <;> ring

theorem six_le : (matrix (exps six)).rank ≤ 3 := by
  let x := term (1 : ℤ)
  apply equation_bound _ (-(1+x+x^2)) 1
  intro r
  simp only [matrix, of_apply, exps, powers]
  fin_cases r <;> simp [six, x] <;> ring

def Exact {R : Type*} (A : Matrix R (Fin 4) (Frac ℤ)) :=
  A.rank = 3 ∧ Distinct A id ∧ Partition A 2 3 ∧ ∀ k, Partition A 2 k → 3 ≤ k

theorem exact_of_frequency {n : ℕ} {u : Fin n → Fin 4 → ℤ}
    (size : 5 ≤ n) (le : (matrix u).rank ≤ 3)
    (sep : Separated u) (freq : Frequency u 2) : Exact (matrix u) := by
  let e : Fin 3 ↪ Fin 4 := ⟨Fin.castSucc, Fin.castSucc_injective _⟩
  have apart : Distinct (matrix u) id := by
    intro i j ne z hz
    have more : 2 < Fintype.card (↥(Set.univ : Set (Fin n))) := by simpa using
      (show 2 < n by omega)
    exact freq.apart Set.univ more i j ne z (fun r => hz r)
  have least (k : ℕ) (p : Partition (matrix u) 2 k) : 3 ≤ k := by
    have b := lower sep freq e p
    rw [Fintype.card_fin, max_self] at b
    omega
  have eq : (matrix u).rank = 3 := by
    by_contra bad
    have cut : Distinct (matrix u) e := fun i j ne => apart _ _ (e.injective.ne ne)
    have h : ((matrix u).submatrix id e).rank < Fintype.card (Fin 3) := by
      rw [Fintype.card_fin]
      exact lt_of_le_of_lt (rank_submatrix_le _ _ _) (by omega)
    have p := from_selection (k := 2) (d := 2) cut h le (by decide)
    exact (by decide : ¬3 ≤ 2) (least 2 p)
  exact ⟨eq,apart,rank_three eq ⟨id,apart⟩,least⟩

theorem five_exact : Exact (matrix (exps five)) := by
  apply exact_of_frequency (by decide) five_le
  · unfold Separated
    decide +kernel
  · unfold Frequency
    decide +kernel

theorem six_exact : Exact (matrix (exps six)) := by
  apply exact_of_frequency (by decide) six_le
  · unfold Separated
    decide +kernel
  · unfold Frequency
    decide +kernel

end Sharp
end Mettapedia.Combinatorics.WitnessRigidity.Laurent
