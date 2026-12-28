import Mettapedia.Combinatorics.WitnessRigidity.WitnessCountProducts

/-!
# Simultaneous divisibility forced by a modular counting lower bound
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.WitnessCount
open Finset InversionBatches SharedNot GateBudget DisjunctionCost NestedCost CommonPhase
open scoped Classical

variable {X Y Z W : Type*}

noncomputable section

variable {p r q n m i j t a b : ℕ}

variable {S : Pool X} {f g : X → ZMod p}

def HardAt (S : Pool X) (p : ℕ) (D : X → Bool) (b : ℕ) :=
  ¬ Counter S p (fun x => if D x then 1 else 0) b

variable {D : X → Bool}

theorem indistinguishable (hd : HardAt S p D b) (h : Counter S p f b)
    (hy : ∀ x, D x = true → f x = 1) : ∃ x, D x = false ∧ f x ≠ 0 := by
  by_contra hn
  apply hd
  have he : f = fun x => if D x then 1 else 0 := by
    funext x
    cases hx : D x with
    | true => exact hy _ hx
    | false => exact not_ne_iff.mp fun h => hn ⟨x,hx,h⟩
  rwa [← he]

variable {U : Type} [Fintype U] {C : Bank U} {V : X × U → Bool}

theorem divisible (hp : p.Prime) (hd : HardAt S p D b)
    (hv : Size (ports S C) V t)
    (hy : ∀ x, D x = true → p^r ∣ (accepts V x).card)
    (hc : price (p^r) t C.width ≤ b) :
    ∃ x, D x = false ∧ p^r ∣ (accepts V x).card := by
  have h := (count_test hp r hv).more hc
  obtain ⟨x,hx,he⟩ := indistinguishable hd h (fun x hx => by simp [test,hy x hx])
  exact ⟨x,hx,by by_contra hn; exact he (by simp [test,hn])⟩

theorem positive_multiple (hp : p.Prime) (hd : HardAt S p D b)
    (hv : Size (ports S C) V t)
    (hV : ∀ x, D x = true ↔ (accepts V x).card = 0)
    (hc : price (p^r) t C.width ≤ b) :
    ∃ x, D x = false ∧ p^r ∣ (accepts V x).card ∧ p^r ≤ (accepts V x).card := by
  obtain ⟨x,hx,h⟩ := divisible hp hd hv
    (fun x hx => by rw [(hV x).mp hx]; exact dvd_zero _) hc
  have hh : (accepts V x).card ≠ 0 := fun he => Bool.false_ne_true (hx.symm.trans ((hV x).mpr he))
  exact ⟨x,hx,h,Nat.le_of_dvd (Nat.pos_of_ne_zero hh) h⟩

/-- Distinct verifiers may use different numbers of bits, projections
and divisibility thresholds. All are tested on the same input. -/
structure Probe (S : Pool X) where
  word : Type
  finite : Fintype word
  bank : @Bank word finite
  gate : X × word → Bool
  cost : ℕ
  level : ℕ
  verified : Size (@ports X S word finite bank) gate cost

attribute [instance] Probe.finite

def Probe.mass (A : Probe S) (x : X) := (accepts A.gate x).card
def Probe.fee (A : Probe S) (p : ℕ) := price (p^A.level) A.cost A.bank.width

theorem simultaneous {I : Type*} (hp : p.Prime) (hd : HardAt S p D b)
    (s : Finset I) (A : I → Probe S)
    (hy : ∀ i ∈ s, ∀ x, D x = true → p^(A i).level ∣ (A i).mass x)
    (hc : 5 + ∑ i ∈ s, (A i).fee p ≤ b) :
    ∃ x, D x = false ∧ ∀ i ∈ s, p^(A i).level ∣ (A i).mass x := by
  let f (i : I) := test p (p^(A i).level) (A i).gate
  have h := (combine s f (fun i => (A i).fee p)
    (fun i _ => count_test hp _ (A i).verified)).more hc
  have hh (x : X) (hx : D x = true) : ∏ i ∈ s, f i x = 1 := by
    apply prod_eq_one
    intro i hi
    exact ite_eq_left (hy i hi x hx)
  obtain ⟨x,hx,he⟩ := indistinguishable hd h hh
  refine ⟨x,hx,?_⟩
  intro i hi
  by_contra hn
  apply he
  exact prod_eq_zero hi (ite_eq_right hn)

end

end Mettapedia.Combinatorics.WitnessRigidity.WitnessCount
