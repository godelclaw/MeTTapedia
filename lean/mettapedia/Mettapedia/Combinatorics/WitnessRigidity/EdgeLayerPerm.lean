import Mettapedia.Combinatorics.WitnessRigidity.EdgeLayerLine
import Mathlib.Data.Fintype.Perm
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.GroupTheory.Perm.Support

/-!
# Affine lines of permutation differences

At an input moved by the relative permutation, a tight edge of the
difference fixes the first image. If h inputs move, at most (n-h)!
distinct first permutations can share all these tight edges.
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.EdgeLayer
open Equiv Equiv.Perm Finset

variable {A J : Type*} [DecidableEq A]

def edge (p : Perm A) (x : A × A) : ℚ := if p x.1 = x.2 then 1 else 0

def score (p q : J → Perm A) (j : J) (x : A × A) : ℚ :=
  edge (p j) x - edge (q j) x

theorem score_le (p q : J → Perm A) (j : J) (x : A × A) : score p q j x ≤ 1 := by
  unfold score edge
  split_ifs <;> norm_num

variable [Fintype A] [Fintype J] {p q : J → Perm A}

theorem shared_image {i j : J} (h : j ∈ sharing (score p q) i)
    {a : A} (ha : a ∈ ((p i)⁻¹ * q i).support) : p j a = p i a := by
  have ne : q i a ≠ p i a := by
    simpa only [mem_support, mul_apply, ne_eq, Perm.inv_eq_iff_eq] using ha
  have tight : score p q i (a, p i a) = 1 := by simp [score, edge, ne]
  have atj := sharing_iff.mp h _ tight
  by_contra bad
  simp [score, edge, bad] at atj
  split at atj <;> norm_num at atj

theorem shared_bound (hp : Function.Injective p) (q : J → Perm A) (i : J) :
    #(sharing (score p q) i) ≤
      (Fintype.card A - #((p i)⁻¹ * q i).support).factorial := by
  rw [← card_compl, ← card_perms_of_finset]
  apply card_le_card_of_injOn (fun j => (p i)⁻¹ * p j)
  · intro j hj
    apply mem_perms_of_finset_iff.mpr
    intro x h
    apply mem_compl.mpr
    intro hx
    exact h (by rw [mul_apply, Perm.inv_eq_iff_eq]; exact shared_image hj hx)
  · exact (fun _ _ _ _ e => hp (mul_left_cancel e))

omit [Fintype J] in
theorem moved (ne : ∀ j, p j ≠ q j) (i : J) :
    2 ≤ #((p i)⁻¹ * q i).support := by
  apply two_le_card_support_of_ne_one
  exact fun e => ne i (by simpa using (inv_mul_eq_iff_eq_mul.mp e).symm)

theorem shared_cap (hp : Function.Injective p) (ne : ∀ j, p j ≠ q j) (i : J) :
    #(sharing (score p q) i) ≤ (Fintype.card A - 2).factorial :=
  (shared_bound hp q i).trans (Nat.factorial_le (Nat.sub_le_sub_left (moved ne i) _))

theorem perm_line_bound (hp : Function.Injective p) (ne : ∀ j, p j ≠ q j)
    (line : OnLine (score p q)) :
    Fintype.card J ≤ 2 * (Fintype.card A - 2).factorial :=
  line.bound (score_le p q) (shared_cap hp ne)

/-- A full line on four or more letters forces transpositions everywhere. -/
theorem perm_line_swap (hp : Function.Injective p) (ne : ∀ j, p j ≠ q j)
    (line : OnLine (score p q)) (size : 4 ≤ Fintype.card A)
    (full : 2 * (Fintype.card A - 2).factorial ≤ Fintype.card J) (i : J) :
    IsSwap ((p i)⁻¹ * q i) := by
  have h := line.local_bound (score_le p q) (shared_cap hp ne) i
  have b := shared_bound hp q i
  have m := moved ne i
  apply card_support_eq_two.mp
  by_contra bad
  have strict : (Fintype.card A - 3).factorial < (Fintype.card A - 2).factorial :=
    (Nat.factorial_lt (by omega)).mpr (by omega)
  have lower : (Fintype.card A - #((p i)⁻¹ * q i).support).factorial ≤
      (Fintype.card A - 3).factorial := Nat.factorial_le (by omega)
  omega

theorem perm_line_sign (hp : Function.Injective p) (ne : ∀ j, p j ≠ q j)
    (line : OnLine (score p q)) (size : 4 ≤ Fintype.card A)
    (full : 2 * (Fintype.card A - 2).factorial ≤ Fintype.card J) (i : J) :
    sign (q i) = -sign (p i) := by
  have h := (perm_line_swap hp ne line size full i).sign_eq
  rw [map_mul, map_inv, inv_mul_eq_iff_eq_mul] at h
  simpa using h

end Mettapedia.Combinatorics.WitnessRigidity.EdgeLayer
