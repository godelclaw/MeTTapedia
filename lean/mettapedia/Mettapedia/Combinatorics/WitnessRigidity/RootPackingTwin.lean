import Mettapedia.Combinatorics.WitnessRigidity.RootPackingDraw

/-!
# A family separating variable supply from fixed local witnesses
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.RootPacking
open Finset
open scoped Classical

variable {X I : Type*}

noncomputable section

namespace Twin

abbrev Payload (m : ℕ) := Bool ⊕ (Bool × Fin m)
abbrev Site (m : ℕ) := Option Bool ⊕ Payload m

variable {m : ℕ}

def arc : Site m → Site m → Prop
  | .inl (.some _), .inr (.inl _) => True
  | .inl .none, .inr (.inr _) => True
  | .inr (.inl b), .inr (.inr (c,_)) => b = c
  | _, _ => False

def demand (m : ℕ) : Option Bool → ℕ
  | none => m
  | some true => m + 1
  | some false => 1

def sizes (m : ℕ) (i : Option Bool) := demand m i + 1

theorem sum_sizes (m : ℕ) (J : Finset (Option Bool)) :
    ∑ i ∈ J, sizes m i = J.card + ∑ i ∈ J, demand m i := by
  simp [sizes,sum_add_distrib,add_comm]

theorem total (m : ℕ) : ∑ i, demand m i = Fintype.card (Payload m) := by
  simp [Fintype.sum_option,demand,Payload,Fintype.card_sum]
  omega

theorem fits (m : ℕ) : ∑ i, sizes m i = Fintype.card (Site m) := by
  rw [sum_sizes,total,card_univ]
  exact Fintype.card_sum.symm

def twins : Finset (Option Bool) := {some false,some true}

theorem count : twins.card = 2 := by decide

theorem combined (m : ℕ) : ∑ i ∈ twins, demand m i = m + 2 := by
  simp [twins,demand]
  omega

theorem subset {J : Finset (Option Bool)} (hn : none ∉ J) : J ⊆ twins := by
  rintro (_|b) h
  · contradiction
  · cases b <;> simp [twins]

theorem wide {J : Finset (Option Bool)} {D : Finset (Site m)}
    (hd : Fault Sum.inl J D) (hn : none ∉ J) :
    ∃ b : Bool, (Sum.inr (Sum.inl b) : Site m) ∉ D := by
  by_contra! h
  have hh : ({Sum.inr (Sum.inl true), Sum.inr (Sum.inl false)} : Finset (Site m)) ⊆ D := by
    intro x hx
    simp at hx
    rcases hx with rfl|rfl <;> apply h
  have he := card_le_card (subset hn)
  have hl := hd.1
  rw [count] at he
  have hu := card_le_card hh
  simp at hu
  omega

end Twin

end

end Mettapedia.Combinatorics.WitnessRigidity.RootPacking
