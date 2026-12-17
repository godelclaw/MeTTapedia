import Mettapedia.Combinatorics.WitnessRigidity.CircuitPair

/-!
# Exact depth with a paid terminal degree

On m blocks of length 2j+r with terminal degree r, exactly mj
adaptive affine trit queries are necessary and sufficient for parity.
A single shared tree answers all blocks.
-/

open Finset Module
namespace Mettapedia.Combinatorics.WitnessRigidity
namespace Circuit

open Observation

variable {J R B : Type*} [Fintype J] [Fintype R] [Fintype B]
  [DecidableEq J] [DecidableEq R] [DecidableEq B]

theorem enough :
    Queries (target (byRow (B := B) (L := Slots J R) (-1:F)) id)
      (fun _ => Fintype.card R) (bits F id) Set.univ (Fintype.card B * Fintype.card J) := by
  rw [← Fintype.card_prod,← card_univ]
  apply fix_all _ probe probe_cost
  intro U _ eq b
  exact (last (fun i => eq i (mem_univ _)) b).congr fun x _ => (paired b x).symm

theorem depth {n : ℕ} :
    Queries (target (byRow (B := B) (L := Slots J R) (-1:F)) id)
      (fun _ => Fintype.card R) (bits F id) Set.univ n ↔
    Fintype.card B * Fintype.card J ≤ n := by
  refine ⟨fun h => ?_,fun le => .relax le enough⟩
  have t := direct (by decide : (-1:F) ≠ 0) (by decide) h.transfer
  rw [Fintype.card_sum,Fintype.card_prod,Fintype.card_bool,sum_const_nat (fun _ _ => rfl),
    card_univ,Nat.mul_add,← Nat.mul_assoc] at t
  omega

theorem direct_advice {X H L : Type*} [Fintype X] [DecidableEq X] [Fintype H]
    [Fintype L] [DecidableEq L] {p : X → Finset (B × L)}
    {w : B → ℕ} {n : ℕ}
    (inj : Function.Injective p) (A : H → Finset X)
    (codes : ∀ h, Queries (target (byRow (-1:F)) p) w (bits F p) (A h : Set X) n)
    (cover : ∀ x, ∃ h, x ∈ A h) :
    Fintype.card X ≤ Fintype.card H * volume L w (2*n) :=
  block_advice inj (by decide : (-1:F) ≠ 0) (by decide) A
    (fun h => (codes h).transfer) cover

end Circuit
end Mettapedia.Combinatorics.WitnessRigidity
