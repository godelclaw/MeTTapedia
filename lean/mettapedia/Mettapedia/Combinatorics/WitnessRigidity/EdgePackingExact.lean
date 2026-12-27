import Mettapedia.Combinatorics.WitnessRigidity.EdgePackingBuild

/-!
# Permutation arrays with an exponential gap between ordinary ranks
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.EdgePacking
open Matrix Finset

variable {k n : ℕ}

/-- A board on n letters. Every cell is a whole permutation and all
entries use the same matrix of independent edge variables. -/
def Gap (k n : ℕ) :=
  ∃ A : Word (Fin k) → Word (Fin k) → Equiv.Perm (Fin n),
    (of (fun r c => ∏ i, variableEdge i (A r c i))).rank = 4^k ∧
    (of (fun r c => ((Equiv.Perm.sign (A r c) : ℤ) : ℚ))).rank = 6^k

theorem Fits.gap (h : Fits k n) : Gap k n := by
  obtain ⟨P,shape⟩ := h
  obtain ⟨e,s⟩ := generic_ranks P shape
  rw [Fintype.card_fin] at e s
  exact ⟨P.board,e,s⟩

theorem packing (two : 2*k+2 ≤ n) (count : 5*k ≤ 2*n) : Gap k n :=
  (construct two count).gap

theorem budget (k : ℕ) : Gap k (max (2*k+2) ((5*k+1)/2)) := packing (by omega) (by omega)

theorem exponent (n : ℕ) (large : 8 ≤ n) : Gap (2*n/5) n :=
  packing (by omega) (by omega)

theorem ten (m : ℕ) (h : 0 < m) : Gap (4*m) (10*m) := packing (by omega) (by omega)

theorem four : Gap 1 4 := packing (by decide) (by decide)

end Mettapedia.Combinatorics.WitnessRigidity.EdgePacking
