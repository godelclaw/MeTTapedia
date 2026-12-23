import Mettapedia.Combinatorics.WitnessRigidity.HierarchicalChoiceOnce
import Mettapedia.Combinatorics.WitnessRigidity.SeedChoiceFamily
import Mettapedia.Combinatorics.WitnessRigidity.SeedChoiceBudget

/-!
# A read-once formula has a nonzero top alternating sum
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.HierarchicalChoice
open Finset
open scoped Classical
open SeedChoice Disclosure Disclosure.Strategy
variable {I J : Type} [Fintype I] [DecidableEq I] [Nonempty I]
  [Fintype J] [DecidableEq J] [Nonempty J]
variable {f : (I → Bool) → Bool} {g : (J → Bool) → Bool}
variable {Z : Type*} {S : Set Z} {F : (Z → Bool) → Prop}


def opposite (f : (I → Bool) → Bool) (x : I → Bool) := !(f x)

theorem opposite_full (hf : Full f) : Full (opposite f) := by
  obtain ⟨v,hv,ht⟩ := hf
  have he : test v (opposite f) + test v f = 0 := by
    rw [← zero hv,test,test,← sum_add_distrib]
    apply sum_congr rfl
    intro x _
    cases h : f x <;> simp [opposite,h]
  exact ⟨v,hv,by omega⟩

def joinBits (all : Bool) (f : (I → Bool) → Bool) (g : (J → Bool) → Bool) :=
  if all then opposite (nand f g) else nand (opposite f) (opposite g)

theorem join_full (all : Bool) (hf : Full f) (hg : Full g) :
    Full (joinBits all f g) := by
  cases all
  · exact combine (opposite_full hf) (opposite_full hg)
  exact opposite_full (combine hf hg)

omit [Fintype I] [DecidableEq I] [Nonempty I] [Fintype J] [DecidableEq J] [Nonempty J] in
theorem join_value (all : Bool) (f : (I → Bool) → Bool) (g : (J → Bool) → Bool)
    (x : I ⊕ J → Bool) :
    gate all (f (x ∘ Sum.inl) = true) (g (x ∘ Sum.inr) = true) ↔
      joinBits all f g x = true := by
  cases all <;> simp [gate,joinBits,nand,opposite]

def Presented (S : Set Z) (F : (Z → Bool) → Prop) :=
  ∃ (I : Type) (_ : Fintype I) (_ : DecidableEq I) (_ : Nonempty I)
    (u : I → Z) (f : (I → Bool) → Bool),
    Function.Injective u ∧ Set.range u = S ∧ Full f ∧ ∀ x, F x ↔ f (x ∘ u) = true

end Mettapedia.Combinatorics.WitnessRigidity.HierarchicalChoice
