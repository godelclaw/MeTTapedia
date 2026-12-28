import Mettapedia.Combinatorics.WitnessRigidity.WitnessCountCanonical

/-!
# Checking the canonical certificate requires only adjacent comparisons
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.WitnessCount
open Finset InversionBatches SharedNot GateBudget DisjunctionCost NestedCost CommonPhase
open scoped Classical

variable {X Y Z W : Type*}

noncomputable section

variable {p r q n m i j t a b : ℕ}

variable [LinearOrder W] {D : W} {s t : Finset W}

def step (x y : Bool × W) := y.1 = true → x.1 = true ∧ x.2 < y.2

def link (x : Bool × W) : {n : ℕ} → Row W n → Prop
  | 0, _ => True
  | _+1, z => step x (z 0)

theorem after_admit (D : W) (s : Finset W) (x y : Bool × W) :
    admissible D (afterRow s x) y ↔ admissible D s y ∧ step x y := by
  cases h : y.1 <;> simp [admissible,afterRow,step,h]

theorem after_twice {x y : Bool × W} (h : step x y) :
    afterRow (afterRow s x) y = afterRow s y := by
  ext t
  simp only [afterRow,mem_filter]
  constructor
  · exact fun hh => ⟨hh.1.1,hh.2⟩
  rintro ⟨hs,he,ht⟩
  obtain ⟨h₁,h₂⟩ := h he
  exact ⟨⟨hs,h₁,h₂.trans ht⟩,he,ht⟩

theorem after_legal (D : W) (s : Finset W) (x : Bool × W) (z : Row W n) :
    Legal D (afterRow s x) z ↔ Legal D s z ∧ link x z := by
  cases n with
  | zero => simp [Legal,link]
  | succ n =>
    rw [Legal,Legal,after_admit,link]
    constructor
    · rintro ⟨⟨ha,hb⟩,hh⟩
      rw [after_twice hb] at hh
      exact ⟨⟨ha,hh⟩,hb⟩
    rintro ⟨⟨ha,hh⟩,hb⟩
    rw [after_twice hb]
    exact ⟨⟨ha,hb⟩,hh⟩

theorem local_check (D : W) (s : Finset W) (z : Row W (n+1)) :
    Legal D s z ↔ admissible D s (z 0) ∧ Legal D s (rest z) ∧ link (z 0) (rest z) := by
  rw [Legal,after_legal]

def negative : {n : ℕ} → Row W n → Bool
  | 0, _ => false
  | _+1, z => (z 0).1 ^^ negative (rest z)

def polarity (p : ℕ) (b : Bool) : ZMod p := if b then -1 else 1

theorem sign {z : Row W n} (hz : Legal D s z) (p : ℕ) :
    polarity p (negative z) = (-1)^(contents z).card := by
  induction n generalizing s with
  | zero => simp [negative,polarity,contents]
  | succ n ih =>
    have hh := head_absent hz
    rw [Legal] at hz
    rw [negative,contents]
    cases h : (z 0).1 with
    | false => simpa using ih hz.2
    | true =>
      rw [ite_eq_left rfl,card_insert_of_notMem hh,pow_succ,← ih hz.2]
      cases negative (rest z) <;> simp [polarity]

end

end Mettapedia.Combinatorics.WitnessRigidity.WitnessCount
