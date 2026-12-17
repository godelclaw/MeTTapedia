import Mettapedia.Combinatorics.WitnessRigidity.CircuitDeficit

/-!
# The exact count of possible surviving monomials for disjoint blocks
-/

open Finset Module
namespace Mettapedia.Combinatorics.WitnessRigidity
namespace Circuit

open Observation

open Access
variable {B L : Type*} [Fintype L] [DecidableEq L] [DecidableEq B]
  {c : ℕ} {w : B → ℕ} {S : Finset (B × L)}
variable [Fintype B] {K : Type*} [Field K] [DecidableEq K] {a : K}

theorem survivors_iff (na : a ≠ 1) :
    S ∈ survivors (active (byRow a)) (expense w c) ↔ ∑ b, charge w S b ≤ c := by
  simp only [survivors,mem_filter,mem_univ,true_and,charge]
  rw [← deficit (fun b => 2 * #(traceRow S b)) (fun b => Fintype.card L + w b)]
  apply forall_congr'
  intro T
  rw [selected na,rows_sum,card_product,card_univ,expense,sum_add_distrib,
    sum_const_nat (fun _ _ => rfl),mul_sum,add_assoc]

def volume (L : Type*) [Fintype L] [DecidableEq L] (w : B → ℕ) (c : ℕ) :=
  #{S : Finset (B × L) | ∑ b, charge w S b ≤ c}

theorem capacity_eq (na : a ≠ 1) :
    capacity (byRow (L := L) a) w c = volume L w c := by
  unfold capacity volume
  congr 1
  ext S
  rw [survivors_iff na,mem_filter]
  exact ⟨fun h => ⟨mem_univ _,h⟩,And.right⟩

theorem block_advice {X H : Type*} [Fintype X] [DecidableEq X] [Fintype H]
    {p : X → Finset (B × L)} (inj : Function.Injective p)
    (ok : a ≠ 0) (na : a ≠ 1)
    (A : H → Finset X)
    (codes : ∀ h, Runs (target (byRow a) p) w (bits K p) (A h : Set X) c)
    (cover : ∀ x, ∃ h, x ∈ A h) :
    Fintype.card X ≤ Fintype.card H * volume L w c := by
  rw [← capacity_eq na]
  exact advice inj (rows_unit ok) A codes cover

end Circuit
end Mettapedia.Combinatorics.WitnessRigidity
