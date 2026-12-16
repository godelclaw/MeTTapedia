import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Tactic.Ring

/-!
# Restriction codes for read-once De Morgan formulas

Each gate has an absorbing bit. A nonconstant restriction records which
block leaves survived. A binary node stores a left, right or paired code.
Both the outside and the block assignments split at the same gate.
-/

open Finset
namespace Mettapedia.Combinatorics.WitnessRigidity

namespace DeMorgan



/-- The gate with absorber a. False gives AND and true gives OR. -/
def gate (a x y : Bool) : Bool := if x = a then a else y

@[simp] theorem gate_absorb (a x : Bool) : gate a a x = a := by simp [gate]
@[simp] theorem absorb_gate (a x : Bool) : gate a x a = a := by simp [gate]
@[simp] theorem gate_unit (a x : Bool) : gate a (!a) x = x := by cases a <;> simp [gate]
@[simp] theorem unit_gate (a x : Bool) : gate a x (!a) = x := by cases a <;> cases x <;> rfl
@[simp] theorem gate_self (a x : Bool) : gate a x x = x := by cases a <;> cases x <;> rfl

variable {L R : Type} {a b : Bool}

abbrev Branch (L R : Type) := L ⊕ R ⊕ L × R
abbrev Code (L : Type) := Bool ⊕ L

def step (a : Bool) : Code L → Code R → Code (Branch L R)
  | .inl x, .inl y => .inl (gate a x y)
  | .inl x, .inr j => if x = a then .inl a else .inr (.inr (.inl j))
  | .inr i, .inl y => if y = a then .inl a else .inr (.inl i)
  | .inr i, .inr j => .inr (.inr (.inr (i,j)))

variable {x : Code L} {y : Code R}

theorem absorb_iff : step a x y = .inl a ↔ x = .inl a ∨ y = .inl a := by
  cases x <;> cases y <;> simp [step,gate]
  tauto

theorem neutral_iff : step a x y = .inl (!a) ↔ x = .inl (!a) ∧ y = .inl (!a) := by
  cases x <;> cases y <;> cases a <;> simp [step,gate] <;> split <;> simp_all

theorem left_iff (i : L) : step a x y = .inr (.inl i) ↔ x = .inr i ∧ y = .inl (!a) := by
  cases x <;> cases y <;> cases a <;> simp [step] <;> split <;> simp_all

theorem right_iff (j : R) :
    step a x y = .inr (.inr (.inl j)) ↔ x = .inl (!a) ∧ y = .inr j := by
  cases x <;> cases y <;> cases a <;> simp [step] <;> split <;> simp_all

theorem pair_iff (i : L) (j : R) :
    step a x y = .inr (.inr (.inr (i,j))) ↔ x = .inr i ∧ y = .inr j := by
  cases x <;> cases y <;> simp [step] <;> split <;> simp_all

/-- Two sets of inputs and the map that assigns an outcome to each outside input. -/
structure Diagram where
  Out : Type
  Base : Type
  Live : Type
  [env : Fintype Out]
  [base : Fintype Base]
  [symbols : Fintype Live]
  c : ℕ
  n : ℕ
  bits : Bool → Out → ℕ
  cut : Out → Code Live
  eval : Out → Base → Bool
  /-- Coordinatewise majority on outside bits. -/
  median : Out → Out → Out → Out := fun x _ _ => x
  median_same : ∀ x y, median x x y = x := by intros; rfl

attribute [instance] Diagram.env Diagram.base Diagram.symbols

def inner (s : Bool) : Diagram where
  Out := Unit
  Base := Bool
  Live := Unit
  c := 1
  n := 0
  bits _ _ := 0
  cut _ := .inr ()
  eval _ i := i ^^ s

def outer (s : Bool) : Diagram where
  Out := Bool
  Base := Unit
  Live := Empty
  c := 0
  n := 1
  bits p w := if w = p then 1 else 0
  cut w := .inl (w ^^ s)
  eval w _ := w ^^ s
  median x y z := if x = y then x else z
  median_same := by simp

def node (a : Bool) (D E : Diagram) : Diagram where
  Out := D.Out × E.Out
  Base := D.Base × E.Base
  Live := Branch D.Live E.Live
  c := D.c + E.c
  n := D.n + E.n
  bits p w := D.bits p w.1 + E.bits p w.2
  cut w := step a (D.cut w.1) (E.cut w.2)
  eval w i := gate a (D.eval w.1 i.1) (E.eval w.2 i.2)
  median x y z := (D.median x.1 y.1 z.1,E.median x.2 y.2 z.2)
  median_same := by intros; exact Prod.ext (D.median_same _ _) (E.median_same _ _)

inductive Formula : Diagram → Prop
  | inner (s) : Formula (DeMorgan.inner s)
  | outer (s) : Formula (DeMorgan.outer s)
  | node (a : Bool) {D E : Diagram} : Formula D → Formula E → Formula (DeMorgan.node a D E)

variable {D E : Diagram}

theorem Formula.live_card (t : Formula D) :
    Fintype.card D.Live + 1 = 2 ^ D.c := by
  induction t with
  | inner s => change Fintype.card Unit + 1 = 2^1; simp
  | outer s => change Fintype.card Empty + 1 = 2^0; simp
  | @node a D E _ _ ih ik =>
    change Fintype.card (Branch D.Live E.Live) + 1 = 2 ^ (D.c + E.c)
    simp only [Branch, Fintype.card_sum, Fintype.card_prod, pow_add, ← ih, ← ik]
    ring

theorem Formula.code_card (t : Formula D) :
    Fintype.card (Code D.Live) = 2 ^ D.c + 1 := by
  simp only [Code, Fintype.card_sum, Fintype.card_bool, ← t.live_card]
  omega

theorem Formula.positive (t : Formula D) : Nonempty D.Live ↔ 0 < D.c := by
  rw [← Fintype.card_pos_iff]
  have h := t.live_card
  by_cases e : D.c = 0
  · rw [e,pow_zero] at h
    omega
  have := Nat.one_lt_pow e (show 1 < 2 by decide)
  omega

theorem Formula.cost_sum (t : Formula D) (w : D.Out) :
    D.bits false w + D.bits true w = D.n := by
  induction t with
  | inner => rfl
  | outer =>
    change Bool at w
    cases w <;> rfl
  | @node a D E _ _ ih ik =>
    change D.Out × E.Out at w
    simp only [DeMorgan.node]
    have := ih w.1
    have := ik w.2
    omega

theorem Formula.zero_unique (t : Formula D) (p : Bool) {w v : D.Out}
    (h : D.bits p w = 0) (k : D.bits p v = 0) : w = v := by
  induction t with
  | inner => change Unit at w v; rfl
  | outer =>
    change Bool at w v
    cases p <;> cases w <;> cases v <;> first | rfl | contradiction
  | node _ _ _ ih ik =>
    simp only [DeMorgan.node, Nat.add_eq_zero_iff] at h k
    exact Prod.ext (ih h.1 k.1) (ik h.2 k.2)

theorem Formula.nonempty (t : Formula D) : 1 ≤ D.c + D.n := by
  induction t with
  | inner | outer => exact le_rfl
  | node _ _ _ ih ik => simp only [DeMorgan.node]; omega

theorem Formula.both (t : Formula D) (b : Bool) :
    ∃ (w : D.Out) (i : D.Base), D.eval w i = b := by
  induction t with
  | inner s => exact ⟨(),b ^^ s,by simp [DeMorgan.inner]⟩
  | outer s => exact ⟨b ^^ s,(),by simp [DeMorgan.outer]⟩
  | node _ _ _ ih ik =>
    obtain ⟨w,i,h⟩ := ih
    obtain ⟨v,j,k⟩ := ik
    exact ⟨(w,v),(i,j),by simp [DeMorgan.node,h,k]⟩

end DeMorgan

end Mettapedia.Combinatorics.WitnessRigidity
