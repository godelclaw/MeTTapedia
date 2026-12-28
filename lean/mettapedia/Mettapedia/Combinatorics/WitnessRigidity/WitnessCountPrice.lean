import Mettapedia.Combinatorics.WitnessRigidity.WitnessCountCost

/-!
# The cost of detecting a prime power divisor of a witness count
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.WitnessCount
open Finset InversionBatches SharedNot GateBudget DisjunctionCost NestedCost CommonPhase
open scoped Classical

variable {X Y Z W : Type*}

noncomputable section

variable {p r q n m i j t a b : ℕ}

variable {S : Pool X} {f g : X → ZMod p}

/-- A signed modular counter. The fixed five gates in the price pay for
conjoining acceptance bits and combining signs when counters are multiplied. -/
def Counter (S : Pool X) (p : ℕ) (f : X → ZMod p) (t : ℕ) :=
  ∃ (W : Type) (_ : Fintype W) (C : Bank W) (A B : X × W → Bool) (a b : ℕ),
    C.width + a + b + 5 ≤ t ∧ Size (ports S C) A a ∧ Size (ports S C) B b ∧ f = score p A B

def price (q s m : ℕ) := (q-1)*(s+9*m+14)+5

def test {W : Type*} [Fintype W] (p q : ℕ) (V : X × W → Bool) (x : X) : ZMod p :=
  if q ∣ (accepts V x).card then 1 else 0

theorem Counter.more (h : Counter S p f n) (hn : n ≤ m) : Counter S p f m := by
  obtain ⟨W,hw,C,A,B,a,b,hc,ha,hb,he⟩ := h
  exact ⟨W,hw,C,A,B,a,b,hc.trans hn,ha,hb,he⟩

theorem price_eq (n s m : ℕ) :
    (1+m)*n + n*(s+8*m+9) + 4*n + 5 = n*(s+9*m+14)+5 := by
  simp only [Nat.mul_add,Nat.add_mul,one_mul,Nat.mul_left_comm n 8,Nat.mul_left_comm n 9]
  rw [Nat.mul_comm m n,Nat.mul_comm n 9,Nat.mul_comm n 14]
  omega

variable {U : Type} [Fintype U] {C : Bank U} {V : X × U → Bool}

theorem count_test (hp : p.Prime) (r : ℕ) (hv : Size (ports S C) V t) :
    Counter S p (test p (p^r) V) (price (p^r) t C.width) := by
  let n := p^r-1
  refine ⟨Row U n, inferInstance, C.slots n, select C V n, negative ∘ Prod.snd,
    n*(t+8*C.width+9),4*n,?_,?_,?_,?_⟩
  · rw [Bank.width_slots,price_eq]; exact le_rfl
  · exact legal_cost hv (x := Prod.fst) (z := Prod.snd)
      (fun _ hf => ports_left _ hf) (slot_wires _ _)
  · exact negative_cost (C := C) (z := Prod.snd) (slot_wires _ _)
  exact funext fun x => (select_score hp C V r x).symm

end

end Mettapedia.Combinatorics.WitnessRigidity.WitnessCount
