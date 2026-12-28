import Mettapedia.Combinatorics.WitnessRigidity.WitnessCountUnsigned

/-!
# Transfer from an ordinary modular counting lower bound
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.WitnessCount
open Finset InversionBatches SharedNot GateBudget DisjunctionCost NestedCost CommonPhase
open scoped Classical

variable {X Y Z W : Type*}

noncomputable section

variable {p r q n m i j t a b : ℕ}

variable {S : Pool X} {f g : X → ZMod p}

def overhead (p : ℕ) := 9 * (Nat.log 2 p + 1)

def Modular (S : Pool X) (p : ℕ) (f : X → ZMod p) (b : ℕ) :=
  ∃ (U : Type) (_ : Fintype U) (C : Bank U) (V : X × U → Bool) (t : ℕ),
    C.width + t ≤ b ∧ Size (ports S C) V t ∧ ∀ x, ((accepts V x).card : ZMod p) = f x

def Floor (S : Pool X) (p : ℕ) (D : X → Bool) (b : ℕ) :=
  ¬ Modular S p (fun x => if D x then 1 else 0) b

theorem to_modular (hp : p.Prime) (h : Counter S p f n) :
    Modular S p f (n + overhead p) := by
  obtain ⟨U,hu,D,A,B,a,b,hc,ha,hb,rfl⟩ := h
  let C := raw (Fin (Nat.log 2 p + 1))
  have hw : C.width = Nat.log 2 p + 1 := by rw [raw_width,Fintype.card_fin]
  have hl : p-1 < 2^C.width := by
    rw [hw]
    exact lt_of_le_of_lt (Nat.sub_le _ _) (Nat.lt_pow_succ_log_self (by decide) _)
  refine ⟨U × _,inferInstance,D.prod C,unsigned C p A B,_,?_,
    add_sign D hp.one_lt hl ha hb,unsigned_count C hp.one_lt hl A B⟩
  rw [Bank.width_prod,hw,overhead]
  omega

variable {D : X → Bool}

theorem Floor.hard (h : Floor S p D b) (hp : p.Prime) (hn : n + overhead p ≤ b) :
    HardAt S p D n := by
  intro hc
  obtain ⟨U,hu,C,V,t,ht,hv,he⟩ := to_modular hp hc
  exact h ⟨U,hu,C,V,t,ht.trans hn,hv,he⟩

theorem Floor.some_input (h : Floor S p D b) (hp : p.Prime)
    {U : Type} [Fintype U] {C : Bank U} {V : X × U → Bool}
    (hv : Size (ports S C) V t)
    (hV : ∀ x, D x = true ↔ (accepts V x).card = 0)
    (hc : price (p^r) t C.width + overhead p ≤ b) :
    ∃ x, D x = false ∧ p^r ∣ (accepts V x).card ∧ p^r ≤ (accepts V x).card :=
  positive_multiple hp (h.hard hp hc) hv hV le_rfl

theorem Floor.common_input {I : Type*} (h : Floor S p D b) (hp : p.Prime)
    (s : Finset I) (A : I → Probe S)
    (hy : ∀ i ∈ s, ∀ x, D x = true → p^(A i).level ∣ (A i).mass x)
    (hc : (5 + ∑ i ∈ s, (A i).fee p) + overhead p ≤ b) :
    ∃ x, D x = false ∧ ∀ i ∈ s, p^(A i).level ∣ (A i).mass x :=
  simultaneous hp (h.hard hp hc) s A hy le_rfl

end

end Mettapedia.Combinatorics.WitnessRigidity.WitnessCount
