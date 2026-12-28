import Mettapedia.Combinatorics.WitnessRigidity.CrossMassSharp

/-!
# Two variable read sets at fixed control states
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.CrossRead
open Finset CrossMass
open scoped Classical

variable {I A B : Type*}

noncomputable section

abbrev Bits (I : Type*) := I → Bool

structure Reader (I A : Type*) where
  reads : A → Finset I
  answer : A → Bits I

def Fits (L : Reader I A) (a : A) (x : Bits I) :=
  ∀ i ∈ L.reads a, x i = L.answer a i

def Together (L : Reader I A) (R : Reader I B) (a : A) (b : B) :=
  ∃ x, Fits L a x ∧ Fits R b x

/-- All pairs of fitting pieces can be spliced. The relation E used
for counting need only consist of some possible pairs at this cut. -/
structure Sound (edge : I → I → Prop) (L : Reader I A) (R : Reader I B)
    (E : A → B → Prop) : Prop where
  realizable : ∀ ⦃a b⦄, E a b → Together L R a b
  legal : ∀ ⦃a b x⦄, (∃ d, E a d) → (∃ c, E c b) →
    Fits L a x → Fits R b x → ∀ ⦃i j⦄, edge i j → x i = true → x j ≠ true

def Blocks (L : Reader I A) (a : A) (i : I) := i ∈ L.reads a ∧ L.answer a i = false

variable {x y z : Bits I} {L : Reader I A} {R : Reader I B} {a : A} {b : B}
    {E : A → B → Prop} {edge : I → I → Prop} {i j k : I}

theorem Fits.not_blocked (h : Fits L a x) (hi : x i = true) : ¬ Blocks L a i :=
  fun hb => Bool.false_ne_true (hb.2.symm.trans ((h _ hb.1).symm.trans hi))

def turnOn (x : Bits I) (i j k : I) := if k = i ∨ k = j then true else x k

theorem Fits.turn (hp : Fits L a x) (h₁ : ¬ Blocks L a i)
    (h₂ : ¬ Blocks L a j) : Fits L a (turnOn x i j) := by
  intro k hk
  unfold turnOn
  split
  · next h =>
    have ho : L.answer a k ≠ false := by
      intro h₀
      rcases h with rfl|rfl
      · exact h₁ ⟨hk,h₀⟩
      · exact h₂ ⟨hk,h₀⟩
    exact (Bool.not_eq_false _ |>.mp ho).symm
  · exact hp _ hk

theorem Sound.force (h : Sound edge L R E) (he : E a b) (hi : edge i j)
    (hl : ¬ Blocks L a i) (hr : ¬ Blocks R b i) :
    Blocks L a j ∨ Blocks R b j := by
  by_contra! hn
  obtain ⟨x,hx,hy⟩ := h.realizable he
  exact h.legal ⟨_,he⟩ ⟨_,he⟩ (hx.turn hl hn.1) (hy.turn hr hn.2)
    hi (by simp [turnOn]) (by simp [turnOn])

end

end Mettapedia.Combinatorics.WitnessRigidity.CrossRead
