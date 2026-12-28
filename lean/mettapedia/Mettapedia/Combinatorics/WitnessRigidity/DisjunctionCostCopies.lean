import Mettapedia.Combinatorics.WitnessRigidity.DisjunctionCostPair

/-!
# Disjunction preserves the full excess binary count at logarithmic negation budgets
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.DisjunctionCost
open Finset InversionBatches SharedNot GateBudget
open scoped Classical

variable {X Y Z : Type*}

noncomputable section

variable (A : Pointed X) (B : Pointed Y)

theorem left_window : Window (pair A B).toBlock A.toBlock (fun x => (x,B.lo)) :=
  ⟨restrictL A B,(axisL A B).inputs,(axisL A B).bound.trans A.size⟩

theorem right_above : Above (pair A B).toBlock A.toBlock (fun x => (x,B.lo)) B.toBlock := by
  intro x hx
  refine ⟨fun y => (x,y),⟨restrictR A B hx,(axisR A B x).inputs,
    (axisR A B x).bound.trans B.size⟩,?_⟩
  intro y w hw
  change w ∈ joint A B at hw
  simp only [joint,mem_union,mem_image] at hw
  rcases hw with ⟨p,hp,rfl⟩|⟨q,hq,rfl⟩
  · exact le_rfl
  · exact B.bottom _ _ hq

theorem pair_hard {k r : ℕ} (ha : Hard A.toBlock k r) (hb : Hard B.toBlock k r) :
    Hard (pair A B).toBlock (k+1) r :=
  rise (left_window A B) ha (right_above A B) hb

def Space (X : Type*) : ℕ → Type _
  | 0 => X
  | k+1 => Space X k × Space X k

def repeatOr : (k : ℕ) → Pointed (Space X k)
  | 0 => A
  | k+1 => pair (repeatOr k) (repeatOr k)

theorem width (k : ℕ) : (repeatOr A k).width = 2^k * A.width := by
  induction k with
  | zero => change A.width = _; simp
  | succ k ih =>
    change (repeatOr A k).width + (repeatOr A k).width = _
    rw [ih,pow_succ,Nat.mul_comm _ 2,Nat.mul_assoc,two_mul]

theorem iterated {r : ℕ} (h : Hard A.toBlock 0 r) (k : ℕ) :
    Hard (repeatOr A k).toBlock k r := by
  induction k with
  | zero => exact h
  | succ k ih => exact pair_hard _ _ ih ih

variable {k i n L : ℕ}

theorem floor_transfer (h : ∀ ⦃j⦄, Cost A.raw A.out 0 j → L ≤ j)
    (hi : i ≤ k) (hc : Cost (repeatOr A k).raw (repeatOr A k).out i n) :
    L + 2^k * A.width ≤ n + A.width := by
  have hh : Hard A.toBlock 0 (L + 1 - A.width) := by
    intro u v hu hv
    obtain rfl := Nat.eq_zero_of_le_zero hu
    have hl := h hv
    have hw := Cost.tree hv A.needed
    change A.width + _ ≤ v + 1
    omega
  have he := iterated A hh k hi hc
  change (repeatOr A k).width + _ ≤ n + 1 at he
  rw [width] at he
  omega

/-- Strengthening of the disjunction reduction of Cruz (TR26-361).
All the excess binary cost of one copy survives. -/
theorem extract (hi : i ≤ k) (hc : Cost (repeatOr A k).raw (repeatOr A k).out i n) :
    ∃ j, Cost A.raw A.out 0 j ∧ j + 2^k * A.width ≤ n + A.width := by
  by_contra hn
  have hl : ∀ ⦃j⦄, Cost A.raw A.out 0 j → n + A.width + 1 - 2^k * A.width ≤ j := by
    intro j hj
    have h : ¬ j + 2^k * A.width ≤ n + A.width := fun he => hn ⟨j,hj,he⟩
    omega
  have he := floor_transfer A hl hi hc
  omega

end

end Mettapedia.Combinatorics.WitnessRigidity.DisjunctionCost
