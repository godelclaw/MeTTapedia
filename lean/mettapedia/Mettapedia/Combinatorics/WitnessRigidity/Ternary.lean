import Mettapedia.Combinatorics.WitnessRigidity.Degree
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod

/-!
# Affine checks modulo three

The system need not have independent rows. For a sharp bound on a
consistent system one uses a basis of its equations. Variables may
occur in multiple rows, with any coefficients and offsets.
-/

open Finset
namespace Mettapedia.Combinatorics.WitnessRigidity

variable {ι J : Type*} [Fintype ι] [DecidableEq ι] [Fintype J]

/-- Truth value of a system with one affine equation per row. -/
def system (a : J → ι → ZMod 3) (b : J → ZMod 3) (x : Finset ι) : ZMod 3 :=
  if ∀ j, (∑ i ∈ x, a j i) = b j then 1 else 0

theorem check_eq (z : ZMod 3) : 1 - z*z = if z = 0 then 1 else 0 := by
  revert z
  decide

theorem system_cost (a : J → ι → ZMod 3) (b : J → ZMod 3) :
    Cost (system a b) (2 * Fintype.card J) := by
  let L (j : J) (x : Finset ι) := (∑ i ∈ x, a j i) - b j
  have hl (j : J) : LinearForm (L j) :=
    ⟨-b j, a j, fun x => sub_eq_neg_add _ _⟩
  let g (j : J) (x : Finset ι) := 1 - L j x * L j x
  have hg (j : J) : Cost (g j) 2 :=
    (Cost.one.mono (by decide : 0 ≤ 2)).sub ((hl j).cost.mul (hl j).cost)
  have he : system a b = fun x => ∏ j, g j x := by
    funext x
    unfold system
    split
    · rename_i h
      exact (prod_eq_one (fun j _ => by simp [g, L, h j])).symm
    · rename_i h
      push Not at h
      obtain ⟨j, hj⟩ := h
      exact (prod_eq_zero (mem_univ j) (by simp [g, check_eq, L, hj, sub_eq_zero])).symm
  rw [he]
  have h := Cost.prod univ (c := fun _ => 2) (fun j _ => hg j)
  rw [sum_const_nat (m := 2) (fun _ _ => rfl), card_univ, mul_comm] at h
  exact h

theorem system_degree (a : J → ι → ZMod 3) (b : J → ZMod 3) :
    DegreeLE (system a b) (2 * Fintype.card J) :=
  (system_cost a b).degree

omit [DecidableEq ι] in
theorem system_weight (a : J → ι → ZMod 3) (b : J → ZMod 3) :
    weight (system a b) =
      (univ.filter fun x : Finset ι => ∀ j, (∑ i ∈ x, a j i) = b j).card := by
  simp [weight, system]

theorem system_gap (a : J → ι → ZMod 3) (b : J → ZMod 3) :
    let w := (univ.filter fun x : Finset ι => ∀ j, (∑ i ∈ x, a j i) = b j).card
    w = 0 ∨ 4^Fintype.card J * w = 2^Fintype.card ι ∨
      5 * 2^Fintype.card ι ≤ 4 * (4^Fintype.card J * w) := by
  have h := (system_degree a b).gap
  rw [system_weight, pow_mul, show (2:ℕ)^2 = 4 from rfl] at h
  exact h

def hit (n : ℕ) := univ.filter fun s : Finset (Fin n) => (s.card : ZMod 3) = 0

theorem hit_four : (hit 4).card = 5 := by decide
theorem hit_two : (hit 2).card = 1 := by decide

/-- A four-bit equation, independent zero-pairs and unrestricted bits. -/
theorem padded (k u : ℕ) :
    Fintype.card (↥(hit 4) × (Fin k → ↥(hit 2)) × (Fin u → Bool)) = 5 * 2^u := by
  simp [Fintype.card_prod, hit_four, hit_two]

end Mettapedia.Combinatorics.WitnessRigidity
