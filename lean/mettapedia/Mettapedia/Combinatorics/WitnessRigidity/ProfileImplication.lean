import Mettapedia.Combinatorics.WitnessRigidity.DynamicCoverSplice
import Mathlib.Data.List.Chain

/-!
# Realising every entry of a family of two-element lists

An implication system carries an involution reversing every arrow.
We want each literal individually to be realised in some global choice.
A closed partial choice extends whenever no literal reaches its opposite.
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.Profile
open Relation DynamicCover

section Extension
variable {A : Type*} (r : A → A → Prop) (opp : A → A)

def Consistent (s : A → Prop) : Prop :=
  (∀ a b, s a → ReflTransGen r a b → s b) ∧ (∀ a, s a → ¬s (opp a))

variable {r opp}
variable (inv : Function.Involutive opp)
  (contra : ∀ a b, r a b → r (opp b) (opp a))
  (safe : ∀ a, ¬ReflTransGen r a (opp a))

include contra in
theorem reverse_reach {a b : A} (h : ReflTransGen r a b) :
    ReflTransGen r (opp b) (opp a) := by
  induction h with
  | refl => exact .refl
  | tail _ step ih => exact .head (contra _ _ step) ih

include inv contra safe in
theorem extend_choice {s : A → Prop} (h : Consistent r opp s) (a : A)
    (fresh : ¬s (opp a)) :
    Consistent r opp (fun b => s b ∨ ReflTransGen r a b) := by
  refine ⟨?_, ?_⟩
  · rintro b c (p | p) step
    · exact .inl (h.1 _ _ p step)
    · exact .inr (p.trans step)
  · rintro b (p | p) (q | q)
    · exact h.2 _ p q
    · exact fresh (h.1 b _ p (by simpa only [inv b] using reverse_reach contra q))
    · exact fresh (h.1 _ _ q (reverse_reach contra p))
    · exact safe a (q.trans (reverse_reach contra p))

include inv contra safe in
theorem complete_choice [Fintype A] {s : A → Prop} (h : Consistent r opp s) :
    ∃ t, Consistent r opp t ∧ (∀ a, s a → t a) ∧ (∀ a, t a ∨ t (opp a)) := by
  classical
  suffices ∀ f : Finset A, ∃ t, Consistent r opp t ∧ (∀ a, s a → t a) ∧
      (∀ a ∈ f, t a ∨ t (opp a)) by simpa using this Finset.univ
  intro f
  induction f using Finset.induction_on with
  | empty => exact ⟨s, h, fun _ => id, by simp⟩
  | @insert a f _ ih =>
    obtain ⟨t, ht, sub, total⟩ := ih
    by_cases ha : t (opp a)
    · exact ⟨t, ht, sub, (Finset.forall_mem_insert a f _).mpr ⟨.inr ha, total⟩⟩
    refine ⟨_, extend_choice inv contra safe ht a ha, fun b p => .inl (sub b p),
      (Finset.forall_mem_insert a f _).mpr ⟨.inl (.inr .refl), ?_⟩⟩
    intro b hb
    exact (total b hb).imp Or.inl Or.inl

include inv contra safe in
theorem realise [Fintype A] (a : A) :
    ∃ t, Consistent r opp t ∧ t a ∧ (∀ b, t b ∨ t (opp b)) := by
  have h : Consistent r opp (fun _ => False) := by simp [Consistent]
  obtain ⟨t, ht, sub, total⟩ :=
    complete_choice inv contra safe (extend_choice inv contra safe h a id)
  exact ⟨t, ht, sub a (.inr .refl), total⟩

end Extension

variable {V : Type*}

abbrev Literal (V : Type*) := V × Bool
def other (p : Literal V) : Literal V := (p.1, !p.2)

theorem other_inv : Function.Involutive (other (V := V)) := by
  rintro ⟨a, b⟩
  simp [other]

def shade (x : Colour) (b : Bool) : Colour := if b then x+1 else x+2

theorem shade_range (x y : Colour) : y ≠ x ↔ ∃ b, shade x b = y := by decide +revert

theorem shade_inj (x : Colour) : Function.Injective (shade x) := by
  unfold Function.Injective
  decide +revert

def Force (E : V → V → Prop) (x : V → Colour) (a b : Literal V) :=
  E a.1 b.1 ∧ shade (x a.1) a.2 = shade (x b.1) (!b.2)

def Row (E : V → V → Prop) (x y : V → Colour) : Prop :=
  Proper E y ∧ ∀ v, y v ≠ x v

def Full (E : V → V → Prop) (x : V → Colour) : Prop :=
  ∀ v c, c ≠ x v → ∃ y, Row E x y ∧ y v = c

variable {E : V → V → Prop} {x : V → Colour}

theorem force_contra (symm : Std.Symm E) (x : V → Colour)
    (a b : Literal V) (h : Force E x a b) : Force E x (other b) (other a) :=
  ⟨symm.symm _ _ h.1, by simpa [other] using h.2.symm⟩

theorem full_of_safe [Fintype V] (symm : Std.Symm E)
    (safe : ∀ a, ¬ReflTransGen (Force E x) a (other a)) : Full E x := by
  intro v c hc
  obtain ⟨b, hb⟩ := (shade_range _ _).mp hc
  obtain ⟨t, ht, hr, total⟩ := realise other_inv (force_contra symm x) safe (v, b)
  have ex (w : V) : ∃ a : Bool, t (w, a) := by
    rcases total (w, false) with h | h
    · exact ⟨_, h⟩
    · exact ⟨true, h⟩
  choose f hf using ex
  refine ⟨fun w => shade (x w) (f w),
    ⟨?_, fun w => (shade_range _ _).mpr ⟨_, rfl⟩⟩, ?_⟩
  · intro i j e eq
    exact ht.2 _ (hf j) (ht.1 _ _ (hf i) (.single
      ⟨e, by simpa [other] using eq⟩))
  · have eq : f v = b := by
      by_contra hn
      have be : (!b) = f v := by revert hn; cases b <;> cases f v <;> decide
      exact ht.2 _ hr (by simpa [other, be] using hf v)
    exact (congrArg (shade (x v)) eq).trans hb

theorem row_injective {z : V → Colour} (full : Full E x)
    (same : ∀ y, Row E x y → Row E z y) : x = z := by
  funext v
  by_contra hn
  obtain ⟨y, hy, eq⟩ := full v (z v) (Ne.symm hn)
  exact (same y hy).2 v eq

end Mettapedia.Combinatorics.WitnessRigidity.Profile
