import Mettapedia.Combinatorics.WitnessRigidity.ArraySpreadTail

/-!
# Charging a forced mask by its forgotten colors
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.ArraySpread
open Finset Module
open scoped Classical

noncomputable section

variable {I J K : Type} {S T U V W X Y : Finset J} {i j : I} {x y : J}
variable {d n m t k r a b h l q p u v s : ℕ} {G H A B : Finset I} {Z F : I → Finset J}


variable [NeZero b] {f g : J → Fin b}


def force (X : Finset J) (f : J → Fin b) (x : J) : Fin b :=
  if x ∈ X then 0 else f x

def saved (X : Finset J) (f : J → Fin b) := fun x : ↥X => f x.val

theorem recover (he : force X f = force X g) (hs : saved X f = saved X g) : f = g := by
  funext x
  by_cases hx : x ∈ X
  · exact congrFun hs ⟨x,hx⟩
  simpa [force,hx] using congrFun he x

variable [Fintype J]

def mask (f : J → Fin b) := univ.filter fun x => f x = 0

theorem forced (X : Finset J) (f : J → Fin b) : mask (force X f) = X ∪ mask f := by
  ext x
  by_cases hx : x ∈ X <;> simp [mask,force,hx]

theorem force_le (X : Finset J) (P : (J → Fin b) → Prop) :
    (univ.filter fun f => P (force X f)).card ≤ b^X.card * (univ.filter P).card := by
  let W := (univ : Finset (↥X → Fin b)) ×ˢ univ.filter P
  have hh : (univ.filter fun f => P (force X f)).card ≤ W.card := by
    refine card_le_card_of_injOn (fun f => (saved X f,force X f)) ?_ ?_
    · intro f hf
      exact mem_product.mpr ⟨mem_univ _,mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hf).2⟩⟩
    intro f _ g _ he
    exact recover (congrArg Prod.snd he) (congrArg Prod.fst he)
  simpa [W,Fintype.card_fun] using hh

end

end Mettapedia.Combinatorics.WitnessRigidity.ArraySpread
