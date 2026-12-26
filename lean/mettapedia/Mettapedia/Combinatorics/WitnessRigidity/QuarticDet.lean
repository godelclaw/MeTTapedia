import Mettapedia.Combinatorics.WitnessRigidity.QuarticCycle
import Mettapedia.Combinatorics.WitnessRigidity.LaurentField
import Mathlib.Tactic.LinearCombination

/-!
# Cancellation on an eight-cycle

A Laurent determinant vanishes only if its positive and negative
parts have the same support. In the cycle normalization one term
on each side is constant, and these two terms cancel directly.
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.Laurent.Cycle
open Matrix AddMonoidAlgebra

variable {Γ : Type*} [AddCommGroup Γ]

noncomputable def poly (l : List Γ) := (l.map X).sum

theorem coeff_pos (l : List Γ) (t : Γ) :
    0 < (poly l).coeff t ↔ t ∈ l := by
  classical
  have aux (s : List Γ) : (poly s).coeff t = (s.count t : ℚ) := by
    induction s with
    | nil => simp [poly]
    | cons a s ih =>
      rw [show poly (a::s) = X a + poly s from rfl, coeff_add, Finsupp.add_apply, ih]
      by_cases eq : a = t
      · subst a
        simp [X, add_comm]
      · simp [X, eq, Ne.symm eq]
  rw [aux]
  simp

noncomputable def total (l : List Γ) : Frac Γ := (l.map term).sum

theorem support {l r : List Γ} (e : total l = total r) (t : Γ) : t ∈ l ↔ t ∈ r := by
  have ev (s : List Γ) : algebraMap (Pol Γ) (Frac Γ) (poly s) = total s := by
    simp [poly, total, map_list_sum, List.map_map, Function.comp_def]
    rfl
  have eq := IsFractionRing.injective (Pol Γ) (Frac Γ) ((ev l).trans (e.trans (ev r).symm))
  rw [← coeff_pos, ← coeff_pos, eq]

def grid (a b c d w x y z : Γ) : Matrix (Fin 4) (Fin 4) Γ :=
  !![0,0,a,w; x,0,0,b; c,y,0,0; 0,d,z,0]

theorem formula (a b c d w x y z : Γ) :
    (matrix (grid a b c d w x y z)).det =
      total (even a b c d w x y z) - total (odd a b c d w x y z) := by
  have one : term (0 : Γ) = 1 := by rw [term, X_zero, map_one]
  rw [det_succ_row_zero]
  simp [Fin.sum_univ_succ, det_fin_three, Fin.succAbove, grid, matrix, one,
    even, odd, total, term_add]
  ring

variable [LinearOrder Γ] [IsOrderedAddMonoid Γ] {a b c d w x y z : Γ}

theorem obstruction (p : Positive a b c d w x y z) (s : Separate a b c d w x y z) :
    (matrix (grid a b c d w x y z)).det ≠ 0 := by
  rw [formula, sub_ne_zero]
  intro eq
  exact Bad.impossible ⟨p,s,support eq⟩

end Mettapedia.Combinatorics.WitnessRigidity.Laurent.Cycle
