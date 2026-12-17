import Mettapedia.Combinatorics.WitnessRigidity.PuncturedCubes
import Mettapedia.Combinatorics.WitnessRigidity.SupportMaps
import Mettapedia.Combinatorics.WitnessRigidity.Affine

/-!
# Parity of affine readings at a missing corner

A Boolean affine reading on a punctured cube of dimension at
least three has a unique Boolean continuation to the hole.
Each active direction reverses the sign of the reading, and
only an odd number of reversals affects the total parity.
-/

open Finset
namespace Mettapedia.Combinatorics.WitnessRigidity

namespace Petals

variable {ι K : Type*} [DecidableEq ι] [Field K]
  {P : Finset (Finset ι)} {A C R T x : Finset ι} {i : ι} {m : ℕ}
  {w : Finset ι → K}
variable {J : Type*} [Fintype ι] [Fintype J] [DecidableEq J]
  {h : J → Finset ι → K} {y : Finset J}

theorem extend_bit (big : 3 ≤ A.card) (l : LinearForm w)
    (b : ∀ x ⊆ A, x.Nonempty → w x = 0 ∨ w x = 1) : w ∅ = 0 ∨ w ∅ = 1 := by
  have c := l.cost.mul (l.sub (LinearForm.const 1)).cost
  have z := c _ _ (parity_on K A) ∅ (by simp; omega)
  rw [face_empty,sum_eq_single_of_mem ∅ (mem_powerset.mpr (empty_subset _))] at z
  · simpa [sub_eq_zero] using z
  intro x _ ne
  by_cases a : x ⊆ A
  · rcases b x a (nonempty_iff_ne_empty.mpr ne) with e|e <;> simp [e]
  simp [a]

def sign (h : J → Finset ι → K) (x : Finset ι) := ∏ j, (1 - 2 * h j x)

omit [Fintype ι] [DecidableEq ι] in
theorem sign_value (e : ∀ j, bit K j y = h j x) : sign h x = (-1:K)^y.card := by
  have a (j) : 1 - 2 * h j x = if j ∈ y then -1 else 1 := by
    rw [← e j]
    by_cases v : j ∈ y <;> simp [bit,v]
    ring
  simp only [sign,a,← prod_filter]
  simp

omit [Fintype ι] [DecidableEq ι] [DecidableEq J] in
theorem sign_nonzero (b : ∀ j, h j ∅ = 0 ∨ h j ∅ = 1) : sign h ∅ ≠ 0 := by
  apply prod_ne_zero_iff.mpr
  intro j _
  rcases b j with e|e
  · simp [e]
  rw [e,mul_one,show (1:K) - 2 = -1 by ring]
  exact neg_ne_zero.mpr one_ne_zero

variable [DecidableEq K]

def flips (h : J → Finset ι → K) (i : ι) :=
  (univ.filter fun j => slope (h j) i ≠ 0).card

def active (h : J → Finset ι → K) := univ.filter fun i => (-1:K)^(flips h i) ≠ 1

omit [Fintype ι] in
theorem edge_sign (l : LinearForm w) (n : i ∉ x)
    (a : w x = 0 ∨ w x = 1) (b : w (insert i x) = 0 ∨ w (insert i x) = 1) :
    1 - 2 * w (insert i x) =
      (if slope w i ≠ 0 then -1 else 1) * (1 - 2 * w x) := by
  have t : slope w i ≠ 0 ↔ w (insert i x) ≠ w x := by rw [l.step n]; simp
  simp only [t]
  rcases a with r|r <;> rcases b with s|s <;> simp [r,s] <;> ring

omit [DecidableEq J] in
theorem sign_steps (l : ∀ j, LinearForm (h j))
    (b : ∀ j, ∀ x ⊆ A, h j x = 0 ∨ h j x = 1) : Steps A (active h) (sign h) := by
  intro i hi x s n
  have e (j) := edge_sign (l j) n (b j x s) (b j (insert i x) (insert_subset_iff.mpr ⟨hi,s⟩))
  simp only [sign,e,prod_mul_distrib,← prod_filter,prod_const]
  change (-1:K)^(flips h i) * _ = _
  congr 1
  rcases neg_one_pow_eq_or K (flips h i) with v|v
  · simp [active,v]
  by_cases z : (-1:K) = 1 <;> simp [active,v,z]


end Petals

end Mettapedia.Combinatorics.WitnessRigidity
