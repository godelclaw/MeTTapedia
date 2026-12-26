import Mettapedia.Combinatorics.WitnessRigidity.QuarticDet
import Mathlib.Tactic.FinCases

/-!
# From a singular determinant to two rows with a common ratio

The four rows come with four different equality pairs. The
conclusion must identify *adjacent* rows, since opposite pairs
will later be used to distinguish the remaining two classes.
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.Laurent.Cycle
open Matrix

variable {Γ : Type*} [AddCommGroup Γ]

def ratio (u : Fin 4 → Γ) (j k : Fin 4) := u j - u k

def Adjacent (u : Fin 4 → Fin 4 → Γ) :=
  ∃ i j k, j ≠ k ∧ ratio (u i) j k = ratio (u (i+1)) j k

variable {a b c d w x y z : Γ}

theorem separate (h : ¬ Adjacent (grid a b c d w x y z))
    (p : a ≠ w) (q : b ≠ x) (r : c ≠ y) (s : d ≠ z) :
    Separate a b c d w x y z := by
  have neq (i j k : Fin 4) (ne : j ≠ k) :
      ratio (grid a b c d w x y z i) j k ≠ ratio (grid a b c d w x y z (i+1)) j k :=
    fun e => h ⟨i,j,k,ne,e⟩
  have row0 := And.intro (neq 0 3 1 (by decide)) (And.intro (neq 0 3 2 (by decide))
    (neq 0 3 0 (by decide)))
  have row1 := And.intro (neq 1 0 2 (by decide)) (And.intro (neq 1 0 3 (by decide))
    (neq 1 0 1 (by decide)))
  have row2 := And.intro (neq 2 1 3 (by decide)) (And.intro (neq 2 1 0 (by decide))
    (neq 2 1 2 (by decide)))
  have row3 := And.intro (neq 3 2 0 (by decide)) (And.intro (neq 3 2 1 (by decide))
    (neq 3 2 3 (by decide)))
  simp [grid, ratio, show (3:Fin 4)+1 = 0 by decide] at row0 row1 row2 row3
  unfold Separate
  grind only

variable [LinearOrder Γ] [IsOrderedAddMonoid Γ]

def Strict (u : Fin 4 → Γ) (i : Fin 4) :=
  u i = u (i+1) ∧ u i < u (i+2) ∧ u i < u (i+3) ∧ u (i+2) ≠ u (i+3)

theorem adjacent {u : Fin 4 → Fin 4 → Γ} (rows : ∀ i, Strict (u i) i)
    (det : (matrix (fun i j => u i j - u i i)).det = 0) : Adjacent u := by
  let l i := u i (i+2) - u i i
  let r i := u i (i+3) - u i i
  let v := grid (l 0) (l 1) (l 2) (l 3) (r 0) (r 1) (r 2) (r 3)
  have e : (fun i j => u i j - u i i) = v := by
    funext i j
    have eq := (rows i).1
    fin_cases i <;> fin_cases j <;> simp [v, grid, l, r] <;> exact sub_eq_zero.mpr eq.symm
  have lp (i) : 0 < l i := sub_pos.mpr (rows i).2.1
  have rp (i) : 0 < r i := sub_pos.mpr (rows i).2.2.1
  have apart (i) : l i ≠ r i := fun z => (rows i).2.2.2 (by simpa [l,r] using z)
  have p : Positive (l 0) (l 1) (l 2) (l 3) (r 0) (r 1) (r 2) (r 3) :=
    ⟨lp _, lp _, lp _, lp _, rp _, rp _, rp _, rp _⟩
  rw [e] at det
  have adj : Adjacent v := Classical.byContradiction fun no =>
    obstruction p (separate no (apart 0) (apart 1) (apart 2) (apart 3)) det
  rw [← e] at adj
  simpa only [Adjacent, ratio, sub_sub_sub_cancel_right] using adj

end Mettapedia.Combinatorics.WitnessRigidity.Laurent.Cycle
