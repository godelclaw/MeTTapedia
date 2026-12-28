import Mettapedia.Combinatorics.WitnessRigidity.WitnessCountBank

/-!
# A total order whose adjacent comparisons use linear size
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.WitnessCount
open Finset InversionBatches SharedNot GateBudget DisjunctionCost NestedCost CommonPhase
open scoped Classical

variable {X Y Z W : Type*}

noncomputable section

variable {p r q n m i j t a b : ℕ}

def value : List (W → Bool) → W → ℕ
  | [], _ => 0
  | f :: l, x => value l x + if f x then 2^l.length else 0

theorem value_lt (l : List (W → Bool)) (x : W) : value l x < 2^l.length := by
  induction l with
  | nil => exact Nat.zero_lt_one
  | cons f l ih =>
    rw [value,List.length_cons,pow_succ]
    split <;> omega

theorem value_inj {l : List (W → Bool)} {x y : W} (he : value l x = value l y) :
    ∀ f ∈ l, f x = f y := by
  induction l with
  | nil => simp
  | cons f l ih =>
    have hx := value_lt l x
    have hy := value_lt l y
    rw [value,value] at he
    have hf : f x = f y := by
      cases h₁ : f x <;> cases h₂ : f y <;> simp [h₁,h₂] at he ⊢ <;> omega
    rw [hf] at he
    intro g hg
    rcases List.mem_cons.mp hg with rfl|hg
    · exact hf
    exact ih (Nat.add_right_cancel he) g hg

theorem value_lt_cons (l : List (W → Bool)) (f : W → Bool) (x y : W) :
    decide (value (f::l) x < value (f::l) y) =
      ((!f x && f y) || ((!f x || f y) && decide (value l x < value l y))) := by
  have hx := value_lt l x
  have hy := value_lt l y
  rw [Bool.eq_iff_iff,decide_eq_true_eq,value,value]
  cases f x <;> cases f y <;> simp <;> omega

variable [Fintype W]

@[instance_reducible] def Bank.order (C : Bank W) : LinearOrder W :=
  LinearOrder.lift' (value C.read) (fun _ _ h => C.sep (value_inj h))

def Bank.slots (C : Bank W) (n : ℕ) := (Bank.one.prod C).rows (Fin n)

@[simp] theorem Bank.width_slots (C : Bank W) (n : ℕ) :
    (C.slots n).width = (1 + C.width)*n := by
  rw [slots,width_rows,width_prod,Fintype.card_fin]
  rfl

end

end Mettapedia.Combinatorics.WitnessRigidity.WitnessCount
