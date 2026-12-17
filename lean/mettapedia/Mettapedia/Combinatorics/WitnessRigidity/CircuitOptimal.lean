import Mettapedia.Combinatorics.WitnessRigidity.CircuitSigns
import Mettapedia.Combinatorics.WitnessRigidity.CircuitVolume

/-!
# Exact cost of several parities with terminal polynomial readers

At positive terminal degrees w, the sum of the excess lengths
is necessary and sufficient, even allowing adaptive branches and
shared gates with arbitrary finite local alphabets.
-/

open Finset Module
namespace Mettapedia.Combinatorics.WitnessRigidity
namespace Circuit

open Observation

variable {X K : Type*} [Field K] {V : Set (X → K)} {S : Set X}
  {f g : X → K} {d r s k : ℕ} {D : Finset K}
variable {B : Type*} {p : B → X → K} {w : B → ℕ} {c : ℕ}
variable {L : Type*} [Fintype L]

theorem gather (U : Finset B) (u : B → L → X → K)
    (low : ∀ b j, Fits V S 1 (u b j)) (sgn : ∀ b j, Sign S (u b j))
    (ok : ∀ b, 0 < w b) (eq : ∀ b x, p b x = ∏ j, u b j x)
    (later : ∀ W, V ⊆ W → (∀ b ∈ U, Fits W S (w b) (p b)) → Runs p w W S c) :
    Runs p w V S (c + ∑ b ∈ U, (Fintype.card L - w b)) := by
  classical
  induction U using Finset.induction_on generalizing V with
  | empty => simpa using later V (Set.Subset.refl _) (by simp)
  | @insert b U hb ih =>
    rw [sum_insert hb,add_comm (Fintype.card L - _),← add_assoc,← card_univ]
    apply signs univ (u b) (ok b) (fun j _ => low b j) (fun j _ => sgn b j)
    intro W sub h
    apply ih (fun i j => (low i j).enlarge sub)
    intro Z sup t
    apply later _ (sub.trans sup)
    intro i hi
    rcases mem_insert.mp hi with rfl|a
    · exact (h.enlarge sup).congr fun x _ => (eq _ _).symm
    exact t i a

variable [Fintype B] [DecidableEq B] [DecidableEq L]

def digit (K : Type*) [Field K] (b : B) (j : L) (x : Finset (B × L)) :=
  if (b,j) ∈ x then (-1:K) else 1

omit [Fintype B] [Fintype L] in
theorem digit_cost (b : B) (j : L) :
    Fits (bits K id) Set.univ 1 (digit K b j) := by
  apply fits
  have t := (power (bits K (id : Finset (B × L) → _)) 1).add_mem (constant 1)
    (Submodule.smul_mem _ ((-1:K)-1) (read_bit K id (b,j)))
  convert t using 1
  funext x
  by_cases a : (b,j) ∈ x <;> simp [digit,bit,a]

theorem row_eval (b : B) (x : Finset (B × L)) :
    target (byRow (-1:K)) id b x = ∏ j, digit K b j x := by
  unfold target Access.phase
  rw [← univ_product_univ,prod_product_right]
  apply prod_congr rfl
  intro j _
  rw [prod_eq_single_of_mem b (mem_univ _)]
  · simp [digit,byRow]
  intro i _ ne
  simp [byRow,ne]

theorem attain (ok : ∀ b, 0 < w b) :
    Runs (target (byRow (L := L) (-1:K)) id) w (bits K id) Set.univ
      (∑ b, (Fintype.card L - w b)) := by
  rw [← zero_add (∑ b, (Fintype.card L - w b))]
  exact gather univ (digit K) digit_cost (fun b j x _ => by
    unfold digit; split <;> simp) ok row_eval fun _ _ h => .finish (fun b => h b (mem_univ _))

variable [DecidableEq K]

theorem optimum (odd : (-1:K) ≠ 1) (ok : ∀ b, 0 < w b) :
    Runs (target (byRow (L := L) (-1:K)) id) w (bits K id) Set.univ c ↔
      ∑ b, (Fintype.card L - w b) ≤ c := by
  constructor
  · intro code
    apply (deficit (fun _ : B => Fintype.card L) w).mp
    intro T
    have t := full (rows_unit (neg_ne_zero.mpr one_ne_zero)) code T
    rw [selected odd,card_product,card_univ,expense] at t
    rwa [sum_const_nat (fun _ _ => rfl)]
  intro h
  exact .allow h (attain ok)

end Circuit
end Mettapedia.Combinatorics.WitnessRigidity
