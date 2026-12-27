import Mettapedia.Combinatorics.WitnessRigidity.EdgeWidthPermutation

/-!
# Layered algebraic branching programs with a varying number of states
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.EdgeWidth
open Matrix Finset Module
open scoped Classical

variable {K E : Type*} [Field K] {n : ℕ}

noncomputable section

/-- A homogeneous transition is linear in the current letter.
The field coefficients below are the coefficients of each letter
in the corresponding edge label. -/
structure Program (K E : Type*) [Field K] (n : ℕ) where
  State : ℕ → Type
  finite : ∀ k, Fintype (State k)
  out : ∀ k, State k → Finset (State (k+1))
  label : ∀ k, State k → State (k+1) → E → K
  start : State 0 → K
  read : State n → K

namespace Program

variable (M : Program K E n)

instance stateFinite (k : ℕ) : Fintype (M.State k) := M.finite k

def size (k : ℕ) := Fintype.card (M.State k)

def edges (k : ℕ) := ∑ u, (M.out k u).card

def vertices := ∑ k ∈ range (n+1), M.size k

def cost := ∑ k ∈ range n, M.edges k

def move (k : ℕ) (u : M.State k) (v : M.State (k+1)) (j : E) : K :=
  if v ∈ M.out k u then M.label k u v j else 0

/-- Only indices up to and including n enter the semantics. -/
def left (x : Fin n → E) : (k : ℕ) → M.State k → K
  | 0 => M.start
  | k+1 => fun v =>
      if h : k < n then ∑ u, left x k u * M.move k u v (x ⟨k,h⟩) else 0

def output (x : Fin n → E) := ∑ u, M.left x n u * M.read u

theorem advance (x : Fin n → E) {k : ℕ} (h : k < n) (v : M.State (k+1)) :
    M.left x (k+1) v = ∑ u, M.left x k u * M.move k u v (x ⟨k,h⟩) := by
  simp only [left,dite_eq_left h]

theorem past {k : ℕ} {x y : Fin n → E} (h : ∀ j : Fin n, j.val < k → x j = y j) :
    M.left x k = M.left y k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    ext v
    simp only [left]
    split
    next t =>
      rw [ih (fun j u => h j (by omega)),h ⟨k,t⟩ (Nat.lt_succ_self _)]
    rfl

end Program

end

end Mettapedia.Combinatorics.WitnessRigidity.EdgeWidth
