import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Algebra.Group.Pi.Basic

/-!
# What will separate two equal readings?

Two inputs have the same reading. After a common translation we need
the signed difference of their readings. A single fixed translation
at one initial reading can sometimes witness the cost of all queries.
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.Displacement
open Finset

variable {X Y Z : Type*} [Add X] [Sub Y] {f : X → Y} {A : Finset Z} {r : ℕ}

def response (f : X → Y) (x y t : X) := f (x+t) - f (y+t)

/-- The receiver gets only the message and the future translation. -/
def Before (f : X → Y) (r : ℕ) :=
  ∃ read : Fin r → X → Y, ∀ x y, f x = f y →
    ∃ i, ∀ t, read i t = response f x y t

/-- Both the common reading and the translation are known in advance. -/
def After (f : X → Y) (r : ℕ) :=
  ∀ c t, ∃ read : Fin r → Y, ∀ x y, f x = c → f y = c →
    ∃ i, read i = response f x y t

structure Exact (f : X → Y) (A : Finset Z) : Prop where
  upper : ∃ read : Z → X → Y, ∀ x y, f x = f y →
    ∃ a ∈ A, ∀ t, read a t = response f x y t
  lower : ∃ (c : Y) (t : X) (label : Y → Z), ∀ a ∈ A,
    ∃ x y, f x = c ∧ f y = c ∧ label (response f x y t) = a

theorem before_after (h : Before f r) : After f r := by
  obtain ⟨read,u⟩ := h
  intro c t
  refine ⟨fun i => read i t, fun x y a b => ?_⟩
  obtain ⟨i,e⟩ := u x y (a.trans b.symm)
  exact ⟨i,e t⟩

theorem Exact.sufficient [Nonempty Y] (e : Exact f A) (b : #A ≤ r) : Before f r := by
  classical
  obtain ⟨g⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card ↥A ≤ Fintype.card (Fin r) by simpa using b)
  obtain ⟨read,h⟩ := e.upper
  let d : Fin r → X → Y := Function.extend g (fun z => read z.val)
    (fun _ _ => Classical.arbitrary Y)
  refine ⟨d,fun x y p => ?_⟩
  obtain ⟨z,i,u⟩ := h x y p
  refine ⟨g ⟨z,i⟩,?_⟩
  unfold d
  rw [g.injective.extend_apply]
  exact u

theorem Exact.necessary (e : Exact f A) (b : After f r) : #A ≤ r := by
  classical
  obtain ⟨c,t,label,h⟩ := e.lower
  obtain ⟨read,p⟩ := b c t
  have sub : A ⊆ univ.image (fun i => label (read i)) := by
    intro a ha
    obtain ⟨x,y,u,v,j⟩ := h a ha
    obtain ⟨i,m⟩ := p _ _ u v
    exact mem_image.mpr ⟨i,mem_univ _,(congrArg label m).trans j⟩
  exact (card_le_card sub).trans (card_image_le.trans (by simp))

theorem Exact.price [Nonempty Y] (e : Exact f A) (r : ℕ) :
    (Before f r ↔ #A ≤ r) ∧ (After f r ↔ #A ≤ r) :=
  ⟨⟨fun h => e.necessary (before_after h),e.sufficient⟩,
    ⟨e.necessary,fun h => before_after (e.sufficient h)⟩⟩

end Mettapedia.Combinatorics.WitnessRigidity.Displacement
