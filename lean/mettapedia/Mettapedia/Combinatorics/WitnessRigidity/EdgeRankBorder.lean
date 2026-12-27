import Mettapedia.Combinatorics.WitnessRigidity.EdgeRankLimit

/-!
# Polynomial equations of edge-product secants
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.EdgeRank
open Matrix Finset EdgePacking
open scoped Classical

variable {K V W X T : Type*} [Field K] [Fintype W] [Fintype X] [Fintype V] [Fintype T]

open MvPolynomial

/-- Membership in the common zero set of all polynomials vanishing on
weighted sums of T many maps of the form p ↦ ∏ i, u i (p i). -/
def Border (T : Type*) [Fintype T] (t : Equiv.Perm V → K) :=
  ∀ p : MvPolynomial (Equiv.Perm V) K,
    (∀ y (u : T → V → V → K) c, Expansion y u c → eval y p = 0) → eval t p = 0

theorem Expansion.border {t : Equiv.Perm V → K} {u : T → V → V → K} {c : T → K}
    (h : Expansion t u c) : Border T t :=
  fun _ eq => eq _ _ _ h

/-- A rank bound on a matrix of polynomials passes to the whole
zero set. The determinant of a sufficiently large minor separates
each point violating the bound. -/
theorem Border.transfer {t : Equiv.Perm V → K} (h : Border T t)
    (P : Matrix W X (MvPolynomial (Equiv.Perm V) K)) {b : ℕ}
    (bound : ∀ y (u : T → V → V → K) c, Expansion y u c → (P.map (eval y)).rank ≤ b) :
    (P.map (eval t)).rank ≤ b := by
  obtain ⟨r,eq⟩ := row_basis (P.map (eval t))
  rw [submatrix_map] at eq
  obtain ⟨j,nz⟩ := WideMinors.large_iff_rank.mpr eq
  rw [← WideMinors.map_minors] at nz
  by_contra no
  apply nz
  apply h
  intro y u c exp
  rw [WideMinors.map_minors]
  by_contra ne
  have full : WideMinors.Large ((P.submatrix r id).map (eval y)) := ⟨j,ne⟩
  have le := (rank_submatrix_le (P.map (eval y)) r id).trans (bound y u c exp)
  rw [submatrix_map,WideMinors.large_iff_rank.mp full] at le
  exact no le

theorem Border.rank (A : W → X → Equiv.Perm V) {t : Equiv.Perm V → K}
    (h : Border T t) :
    (test A t).rank ≤ Fintype.card T * (test A (product (indet K))).rank := by
  let P := test A (MvPolynomial.X (R := K))
  have eq (z : Equiv.Perm V → K) : P.map (eval z) = test A z := by
    ext w x
    simp [P,test]
  rw [← eq]
  apply h.transfer P
  intro y u c exp
  rw [eq]
  exact exp.rank A

theorem Border.lower {k n : ℕ} (odd : (2 : K) ≠ 0)
    (h : Border T (signValue K (Y := Fin n))) (room : Fits k n) :
    3^k ≤ Fintype.card T * 2^k := by
  obtain ⟨P,shape⟩ := room
  have le := h.rank P.board
  have eq : (test P.board (product (indet K))).rank = 4^k :=
    (P.edges_rank (indet K) shape indet_regular).trans (by rw [Fintype.card_fin])
  rw [eq,signed_rank P odd,Fintype.card_fin] at le
  apply Nat.le_of_mul_le_mul_right _ (show 0 < 2 ^ k by positivity)
  rw [← mul_pow,mul_assoc,← mul_pow]
  exact le

end Mettapedia.Combinatorics.WitnessRigidity.EdgeRank
