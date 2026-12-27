import Mettapedia.Combinatorics.WitnessRigidity.ComparisonThree

/-!
# When every affine pullback requires one-party coordinates
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.Comparison
open Finset
open scoped Classical

variable {X Y I : Type*}

noncomputable section

/-- A function that is constant across the other player's input. -/
def localTo {B : Type*} (p : Bool) (f : X → Y → B) : Prop :=
  if p then ∀ x y w, f x y = f x w else ∀ y x z, f x y = f z y

def oneParty {B : Type*} (f : X → Y → B) := ∃ p, localTo p f

def separate (Q : Map X Y I) :=
  (∀ x, Function.Injective (Q x)) ∧ (∀ y, Function.Injective (fun x => Q x y))

def localBits (Q : Map X Y I) := ∀ i, oneParty (fun x y => Q x y i)

theorem oneParty.map {B C : Type*} {f : X → Y → B} (h : oneParty f) (g : B → C) :
    oneParty (fun x y => g (f x y)) := by
  obtain ⟨p,h⟩ := h
  refine ⟨p,?_⟩
  cases p <;> simp only [localTo,Bool.false_eq_true,ite_false,ite_true] at h ⊢ <;>
    exact fun _ _ _ => congrArg g (h _ _ _)

theorem oneParty.balance {f : X → Y → Bool} (h : oneParty f) (x z : X) (y w : Y) :
    bit (f x y) + bit (f z w) = bit (f x w) + bit (f z y) := by
  obtain ⟨p,h⟩ := h
  cases p
  · simp only [localTo,Bool.false_eq_true,ite_false] at h
    rw [h y x z,h w z x,add_comm]
  simp only [localTo,ite_true] at h
  rw [h x y w,h z w y]

theorem same_bit : ∀ a b c d,
    bit a + bit b = bit c + bit d → a ≠ c → d = a := by
  unfold bit
  decide +kernel

theorem bit_inj : Function.Injective bit := by
  intro a b
  cases a <;> cases b <;> simp [bit]

theorem parties {f : X → Y → Bool}
    (h : ∀ x z y w, bit (f x y) + bit (f z w) = bit (f x w) + bit (f z y)) :
    oneParty f := by
  by_cases a : ∀ x y w, f x y = f x w
  · exact ⟨true,a⟩
  push Not at a
  obtain ⟨x,y,w,ne⟩ := a
  have base (z) : f z y = f x y := same_bit _ _ _ _ (h x z y w) ne
  have row (z) (u) : f z u = f x u := by
    have e := h x z y u
    rw [base z] at e
    exact bit_inj (by omega)
  exact ⟨false,fun u t z => (row t u).trans (row z u).symm⟩

variable {Q : Map X Y I}

theorem localBits.squares (h : localBits Q) : squares Q :=
  fun x z y w => Or.inr fun i => (h i).balance x z y w

theorem separate.balance (h : separate Q) (t : squares Q) (x z : X) (y w : Y) :
    balanced (Q x y) (Q z w) (Q x w) (Q z y) := by
  rcases t x z y w with (e|e|e|e)|b
  · rw [h.1 x e]; exact fun _ => rfl
  · rw [h.2 y e]; exact fun i => add_comm _ _
  · rw [h.2 w e]; exact fun i => add_comm _ _
  · rw [h.1 z e]; exact fun _ => rfl
  exact b

theorem separate.iff_local [Fintype X] (h : separate Q) :
    preserves Q ↔ localBits Q := by
  rw [square_test]
  exact ⟨fun t i => parties (fun x z y w => h.balance t x z y w i),localBits.squares⟩

end

end Mettapedia.Combinatorics.WitnessRigidity.Comparison
