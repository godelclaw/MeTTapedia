import Mettapedia.Combinatorics.WitnessRigidity.CircuitAdvice

/-!
# Full inputs force every product of outputs to have its true degree
-/

open Finset Module
namespace Mettapedia.Combinatorics.WitnessRigidity
namespace Circuit

open Observation

open Access
variable {X I B K : Type*} [Field K] [DecidableEq K] [Fintype I] [DecidableEq I]
  {p : X → Finset I} {r : B → I → K} {w : B → ℕ} {S : Set X} {d c : ℕ}
variable [Fintype B]

theorem full (ok : ∀ b i, r b i ≠ 0)
    (code : Runs (target r id) w (bits K id) Set.univ c) (T : Finset B) :
    #(active r T) ≤ expense w c T := by
  let U := survivors (active r) (expense w c)
  have size : Fintype.card (Finset I) ≤ #U := by
    simpa only [card_univ,capacity,U] using Runs.finite_bound (w := w) (c := c) Function.injective_id ok univ
      (by simpa using code)
  have t : (univ : Finset I) ∈ U := by
    rw [eq_univ_of_card U (Nat.le_antisymm (card_le_univ U) size)]
    exact mem_univ _
  have bound := (mem_filter.mp t).2 T
  rw [univ_inter] at bound
  omega

variable {L : Type*} [Fintype L] [DecidableEq L] [DecidableEq B]

def byRow (a : K) (b : B) (i : B × L) := if i.1 = b then a else 1

omit [Fintype B] [Fintype L] [DecidableEq L] [DecidableEq K] in
theorem rows_unit {a : K} (ok : a ≠ 0) (b : B) (i : B × L) : byRow a b i ≠ 0 := by
  by_cases h : i.1 = b <;> simp [byRow,h,ok]

omit [DecidableEq L] in
theorem selected {a : K} (na : a ≠ 1) (T : Finset B) :
    active (byRow (L := L) a) T = T ×ˢ univ := by
  ext i
  have val : combined (byRow a) T i = if i.1 ∈ T then a else 1 :=
    prod_ite_eq T i.1 (fun _ => a)
  by_cases h : i.1 ∈ T <;> simp [active,val,na,h]

theorem direct {a : K} (ok : a ≠ 0) (na : a ≠ 1)
    (code : Runs (target (byRow (L := L) a) id) w (bits K id) Set.univ c) :
    Fintype.card B * Fintype.card L ≤ (∑ b, w b)+c := by
  have t := full (rows_unit ok) code univ
  rwa [selected na,card_product,card_univ,card_univ,expense] at t

theorem affine_limit {k : ℕ} {a : K} (ok : a ≠ 0) (na : a ≠ 1)
    (code : Runs (target (byRow (B := B) (L := L) a) id)
      (fun _ => 1) (bits K id) Set.univ (2*k)) :
    Fintype.card B * (Fintype.card L - 1) ≤ 2*k := by
  have t := direct ok na code
  rw [sum_const_nat (fun _ _ => rfl),card_univ,Nat.mul_one] at t
  rw [Nat.mul_sub,Nat.mul_one]
  omega

end Circuit
end Mettapedia.Combinatorics.WitnessRigidity
