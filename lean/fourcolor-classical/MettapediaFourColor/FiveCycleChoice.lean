import MettapediaFourColor.FiveCycleBalance

/-!
# Five positions suffice for a joint choice across a pentagon
-/
namespace FourColor.FiveCycleChoice

open Color KempeBoundarySplit KempeMatchingChromogram
open Fin.NatCast Fin.CommRing

/-- A trace where port i has a colour absent from the other four. -/
def Fan (P : List Color → Prop) (i : Fin 5) : Prop :=
  A P i ∨ B P i ∨ B P (i-2) ∨ B P (i+2)

/-- A trace where the two neighbours of i have the same colour. -/
def Pair (P : List Color → Prop) (i : Fin 5) : Prop :=
  B P i ∨ A P (i-2) ∨ A P (i+2)

/-- If a fan is unavailable on one side, the other shore has a
degree-three port there. Two such ports can be identified. -/
structure Responses (P Q : List Color → Prop) : Prop where
  ear : ∀ i, ¬ Fan P i → B Q i → A Q (i-2) ∨ A Q (i+2)
  two : ∀ i, ¬ Fan P (i-1) → ¬ Fan P (i+1) → Pair Q i

private theorem cone {P : List Color → Prop} (h : ∃ i, A P i) :
    A P 0 ∨ A P 1 ∨ A P 2 ∨ A P 3 ∨ A P 4 := by
  obtain ⟨i,hi⟩ := h
  fin_cases i <;> first | exact .inl hi | exact .inr (.inl hi) |
    exact .inr (.inr (.inl hi)) | exact .inr (.inr (.inr (.inl hi))) |
    exact .inr (.inr (.inr (.inr hi)))

/-- Each position is incident to singleton pairs on both sides
of its parity partition or on neither side. The two responses
rule out disjoint supports. Only twenty propositions occur. -/
theorem common {P Q : List Color → Prop} (p : KempeClosed P) (q : KempeClosed Q)
    (left : ∃ i, A P i) (right : ∃ i, A Q i)
    (pq : Responses P Q) (qp : Responses Q P) :
    ∃ t, P t ∧ Q t := by
  by_contra miss
  have avoid (i : Fin 5) : ¬ (A P i ∧ A Q i) ∧ ¬ (B P i ∧ B Q i) :=
    ⟨fun h => miss ⟨_,h.1,h.2⟩,fun h => miss ⟨_,h.1,h.2⟩⟩
  have all (i : Fin 5) :=
    And.intro (junction p i) (And.intro (junction q i) (And.intro (avoid i)
      (And.intro (pq.ear i) (And.intro (qp.ear i) (And.intro (pq.two i) (qp.two i))))))
  have l := cone left
  have r := cone right
  have h0 := all 0
  have h1 := all 1
  have h2 := all 2
  have h3 := all 3
  have h4 := all 4
  clear all avoid p q left right pq qp miss
  simp only [Fan,Pair,Fin.reduceAdd,Fin.reduceSub] at h0 h1 h2 h3 h4
  grind only

end FourColor.FiveCycleChoice
