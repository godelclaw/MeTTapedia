import Mettapedia.Combinatorics.WitnessRigidity.NestedCostBudget

/-!
# Nested monotone tests of controlled cost, one per positive rank threshold
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.NestedCost
open Finset InversionBatches SharedNot GateBudget DisjunctionCost
open scoped Classical

variable {X Y Z : Type*}

noncomputable section

variable {S T U : Pool X} {p q r f : X → Bool} {k a b s t i j n m : ℕ}
variable {u v : X → ℕ}

def oddBit (u : X → ℕ) (x : X) := decide (u x % 2 = 1)
def threshold (u : X → ℕ) (t : ℕ) (x : X) := decide (t ≤ u x)
def span (k : ℕ) := 2^(k+1)

def Tests (S : Pool X) (u : X → ℕ) (n s : ℕ) :=
  ∀ t, 0 < t → t < n → Budget S (threshold u t) 0 s

def Nested (S : Pool X) (f : X → Bool) (k s : ℕ) :=
  ∃ u, (∀ x, u x < span k) ∧ f = oddBit u ∧ Tests S u (span k) s

theorem span_pos (k : ℕ) : 0 < span k := pow_pos (by decide) _

theorem twice (k : ℕ) : span (k+1) = span k + span k := by
  rw [span,span,pow_succ _ (k+1),mul_two]

theorem nested_more (h : Nested S f k s) (hk : k ≤ i) (hs : s ≤ j) :
    Nested S f i j := by
  obtain ⟨u,hu,he,ht⟩ := h
  have hm : span k ≤ span i := Nat.pow_le_pow_right (by decide) (Nat.succ_le_succ hk)
  refine ⟨u,fun x => lt_of_lt_of_le (hu _) hm,he,?_⟩
  intro t hp hh
  by_cases h : t < span k
  · exact (ht t hp h).relax le_rfl hs
  have hz : threshold u t = fun _ => false := by
    funext x
    have := hu x
    rw [threshold,decide_eq_false_iff_not]
    omega
  rw [hz]
  exact ⟨0,0,le_rfl,Nat.zero_le _,_,.stop _,mem_union_right _ (by simp [constants])⟩

theorem nested_base (h : Cost S f 0 s) : Nested S f 0 s := by
  let u := fun x => (f x).toNat
  have hu (x) : u x < span 0 := by unfold u; cases f x <;> decide
  have hf : f = oddBit u := by
    funext x
    rw [Bool.eq_iff_iff,oddBit,decide_eq_true_eq]
    unfold u
    cases f x <;> decide
  refine ⟨u,hu,hf,?_⟩
  intro t ht ht'
  change t < 2 at ht'
  obtain rfl : t = 1 := by omega
  have he : threshold u 1 = f := by
    funext x
    rw [Bool.eq_iff_iff,threshold,decide_eq_true_eq]
    unfold u
    cases f x <;> decide
  rw [he]
  exact ⟨0,s,le_rfl,le_rfl,h⟩

def stack (p : X → Bool) (u v : X → ℕ) (n : ℕ) (x : X) :=
  if p x then n + v x else u x

theorem stack_lt (p : X → Bool) (hu : ∀ x, u x < n) (hv : ∀ x, v x < n) (x : X) :
    stack p u v n x < n + n := by
  have := hu x
  have := hv x
  unfold stack
  split <;> omega

theorem stack_odd (p : X → Bool) (u v : X → ℕ) (k : ℕ) (x : X) :
    oddBit (stack p u v (span k)) x = if p x then oddBit v x else oddBit u x := by
  cases h : p x
  · simp [oddBit,stack,h]
  · have he : span k = 2^k * 2 := pow_succ _ _
    rw [Bool.eq_iff_iff,oddBit,decide_eq_true_eq,ite_eq_left rfl,oddBit,decide_eq_true_eq,stack,h,
      ite_eq_left rfl,he]
    omega

end

end Mettapedia.Combinatorics.WitnessRigidity.NestedCost
