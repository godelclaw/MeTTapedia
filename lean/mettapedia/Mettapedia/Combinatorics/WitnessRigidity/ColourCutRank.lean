import Mettapedia.Combinatorics.WitnessRigidity.ColourCutProduct

/-!
# Rank from two triangular certificates

For the lower bound we form row combinations which have zeros
before their designated pivot. For the upper bound we give
independent combinations whose entries vanish in the field.
Neither test needs to certify how the combinations were found.
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.ColourCut.Packed
open Matrix

variable {K : Type*} [Field K] {n t b i j x y : ℕ}

theorem before (eq : x % 2^(b*i) = y % 2^(b*i)) (lt : j < i) :
    digit b x j = digit b y j := by
  apply Nat.eq_of_testBit_eq
  intro k
  rw [digit, digit, Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow,
    Nat.testBit_shiftRight, Nat.testBit_shiftRight]
  by_cases hk : k < b
  · have le := Nat.mul_le_mul_left b lt
    rw [Nat.mul_succ] at le
    have low : b*j+k < b*i := by omega
    have h := congrArg (fun z : ℕ => z.testBit (b*j+k)) eq
    simpa [Nat.testBit_mod_two_pow, low, hk] using h
  · simp [hk]

theorem after (eq : x >>> (b*(i+1)) = y >>> (b*(i+1))) (lt : i < j) :
    digit b x j = digit b y j := by
  have le : b*(i+1) ≤ b*j := Nat.mul_le_mul_left b lt
  have e := congrArg (fun z : ℕ => z >>> (b*j-b*(i+1))) eq
  have d : x >>> (b*j) = y >>> (b*j) := by
    simpa only [Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul, ← pow_add,
      Nat.add_sub_of_le le] using e
  rw [digit, digit, d]

theorem same_residue {d : ℕ} (zero : (d : K) = 0) (eq : x % d = y % d) :
    (x : K) - (y : K) = 0 := by
  have keep (z : ℕ) : ((z % d : ℕ) : K) = (z : K) := by
    simpa [zero] using congrArg (Nat.cast : ℕ → K) (Nat.mod_add_div z d)
  rw [← keep x, ← keep y, eq, sub_self]

namespace Format

def pivot (f : Format n) (A : ℕ → ℕ) (i x d : ℕ) :=
  let u := f.product A x
  let v := f.product A f.origin
  (u % 2^(f.cell*i) == v % 2^(f.cell*i)) &&
    (digit f.cell u i == digit f.cell v i + d)

def relation (f : Format n) (A : ℕ → ℕ) (i x d : ℕ) :=
  let u := f.product A x
  let v := f.product A f.origin
  (x >>> (f.coeff*(i+1)) == f.origin >>> (f.coeff*(i+1))) &&
    (digit f.coeff x i == digit f.coeff f.origin i + 1) &&
    (if d = 0 then u == v else
      (List.range n).all fun j => digit f.cell u j % d == digit f.cell v j % d)

variable {f : Format n} {A : ℕ → ℕ} {M : Matrix (Fin n) (Fin n) K}
    {d x : ℕ → ℕ}

theorem Records.lower (h : f.Records A M) (bound : t ≤ n)
    (test : ∀ i < t, f.pivot A i (x i) (d i) = true)
    (units : ∀ i < t, (d i : K) ≠ 0) : t ≤ M.rank := by
  let choose : Fin t → Fin n := Fin.castLE bound
  let z : Fin t → ℕ := fun i => x i
  let B := (f.signed K z * M).submatrix id choose
  simp only [pivot, Bool.and_eq_true, beq_iff_eq] at test
  have tri : B.IsUpperTriangular := by
    intro i j lt
    have hj : j.val < i.val := lt
    change (f.signed K z * M) i (choose j) = 0
    rw [h.signed_eq]
    exact sub_eq_zero.mpr (congrArg (Nat.cast : ℕ → K) (before (test i i.isLt).1 hj))
  have det : B.det ≠ 0 := by
    rw [det_of_isUpperTriangular tri]
    refine Finset.prod_ne_zero_iff.mpr fun i _ => ?_
    change (f.signed K z * M) i (choose i) ≠ 0
    rw [h.signed_eq]
    simpa [choose, z, (test i i.isLt).2] using units i i.isLt
  have rank := rank_of_det_ne_zero det
  rw [Fintype.card_fin] at rank
  exact rank.symm.le.trans ((rank_submatrix_le _ id choose).trans (rank_mul_le_right _ _))

theorem Records.upper (h : f.Records A M) (bound : t ≤ n)
    (test : ∀ i, t ≤ i → i < n → f.relation A i (x i) (d i) = true)
    (zeros : ∀ i, t ≤ i → i < n → (d i : K) = 0) : M.rank ≤ t := by
  let choose : Fin (n-t) → Fin n := fun i => ⟨t+i.val, by omega⟩
  let z : Fin (n-t) → ℕ := fun i => x (choose i)
  let B := f.signed K z
  have le (i) : t ≤ (choose i).val := Nat.le_add_right _ _
  simp only [relation, Bool.and_eq_true, beq_iff_eq] at test
  have row i := test _ (le i) (choose i).isLt
  have tri : (B.submatrix id choose).IsLowerTriangular := by
    intro i j lt
    have hj : (choose i).val < (choose j).val := Nat.add_lt_add_left lt t
    exact sub_eq_zero.mpr (congrArg (Nat.cast : ℕ → K) (after (row i).1.1 hj))
  have det : (B.submatrix id choose).det ≠ 0 := by
    rw [det_of_isLowerTriangular _ tri]
    refine Finset.prod_ne_zero_iff.mpr fun i _ => ?_
    simp [B, signed, z, (row i).1.2]
  have low : n-t ≤ B.rank := by
    have rank := rank_of_det_ne_zero det
    rw [Fintype.card_fin] at rank
    exact rank.symm.le.trans (rank_submatrix_le _ id choose)
  have zero : B * M = 0 := by
    ext i j
    change (f.signed K z * M) i j = 0
    rw [h.signed_eq]
    have r := (row i).2
    split at r
    · simp [z, eq_of_beq r]
    · exact same_residue (zeros _ (le i) (choose i).isLt)
        (eq_of_beq (List.all_eq_true.mp r j (List.mem_range.mpr j.isLt)))
  have add := rank_add_rank_le_card_of_mul_eq_zero zero
  rw [Fintype.card_fin] at add
  omega

end Format
end Mettapedia.Combinatorics.WitnessRigidity.ColourCut.Packed
