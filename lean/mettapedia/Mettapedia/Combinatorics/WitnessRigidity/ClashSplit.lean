import Mettapedia.Combinatorics.WitnessRigidity.ClashHalf

/-!
# Decomposing an additive map as a pair of coordinates with unique sums
-/

open Finset Module
namespace Mettapedia.Combinatorics.WitnessRigidity
namespace Clash

open Lift

variable {X Y Z : Type*} [AddCommGroup X] [Module F X] [AddCommGroup Y] [Module F Y]
  {A B : X → Y} {U V : Z → Y}

structure Split (A B : X → Y) : Prop where
  zero : A 0 = 0
  other : B 0 = 0
  add : ∀ a b, A (a+b)+B (a+b) = (A a+B a)+(A b+B b)
  inj : Function.Injective (fun y => A y + B y)

def Complete (A B : X → Y) : Prop := ∀ y z, ∃ t, A t = A y ∧ B t = B z

omit [Module F X] [Module F Y] in
theorem Split.unique (h : Split A B) (c : Complete A B) {a b d e : X}
    (eq : A a + B b = A d + B e) : A a = A d ∧ B b = B e := by
  obtain ⟨x,g,k⟩ := c a b
  obtain ⟨y,v,w⟩ := c d e
  have t := h.inj (a₁ := x) (a₂ := y) (by dsimp; rw [g,k,v,w,eq])
  subst y
  exact ⟨g.symm.trans v,k.symm.trans w⟩

omit [Module F X] [Module F Y] in
theorem Split.take (h : Split A B) (c : Complete A B) (y : X) :
    ∃ a b, B a = 0 ∧ A b = 0 ∧ A a = A y ∧ B b = B y ∧ a+b = y := by
  obtain ⟨a,u,v⟩ := c y 0
  obtain ⟨b,r,s⟩ := c 0 y
  rw [h.other] at v
  rw [h.zero] at r
  exact ⟨a,b,v,r,u,s,h.inj (by dsimp; rw [h.add,v,r,u,s,add_zero,zero_add])⟩

omit [Module F X] [Module F Y] in
theorem Split.cross (h : Split A B) (c : Complete A B)
    {a b : X} (s : B a = 0) (t : A b = 0) : polar A a b = 0 := by
  obtain ⟨r,u,v⟩ := c a b
  have e : a+b = r := h.inj (by dsimp; rw [h.add,s,t,add_zero,zero_add,u,v])
  simp [polar,e,u,t,h.zero]

omit [Module F X] [Module F Y] in
theorem Split.neg (h : Split A B) (x : X) :
    A (-x)+B (-x) = -(A x+B x) :=
  eq_neg_of_add_eq_zero_left (by rw [← h.add,neg_add_cancel,h.zero,h.other,zero_add])

end Clash
end Mettapedia.Combinatorics.WitnessRigidity
