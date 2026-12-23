import Mettapedia.Combinatorics.WitnessRigidity.BlockChoiceProduct
import Mettapedia.Combinatorics.WitnessRigidity.BlockChoiceList

/-!
# A common bit and disjoint blocks of interchangeable names
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.BlockChoice
open Finset ParityFace Disclosure Disclosure.Strategy
open scoped Classical
open SeedChoice
variable {J B : Type*}
abbrev Site (J B : Type*) := Unit ⊕ J × B
abbrev Data (J B : Type*) := Site J B → Bool

def live (x : Data J B) (j : J) := ∀ b, x (.inr (j,b)) = true

def ok (x : Data J B) (w : J × B) : Prop :=
  live x w.1 ∨ (x (.inr w) = false ∧ x (.inl ()) = true)

def yes (x : Data J B) := decide (x (.inl ()) = true ∨ ∃ j, live x j)

@[simp] theorem yes_iff (x : Data J B) :
    yes x = true ↔ x (.inl ()) = true ∨ ∃ j, live x j := by simp [yes]

theorem sound (x : Data J B) (w : J × B) (h : ok x w) : yes x = true :=
  (yes_iff x).mpr (h.elim (fun h => .inr ⟨_,h⟩) fun h => .inl h.2)

variable [Fintype J] [Fintype B] [DecidableEq J] [DecidableEq B]

theorem full_yes [Nonempty B] : Full (yes (J := J) (B := B)) := by
  let a := fun x : Unit → Bool => !(x ())
  let b := fun x : B → Bool => !(decide (∀ i, x i = true))
  have he : yes = nand a (parallel (fun _ : J => b)) := by
    funext x
    apply Bool.eq_iff_iff.mpr
    simp [nand,a,b,parallel,live]
  rw [he]
  apply combine
  · refine ⟨sign,sign_flip,?_⟩
    have hu : a = fun x : Unit → Bool => !(decide (∀ i, x i = true)) := by
      funext x
      simp [a]
      apply Bool.eq_iff_iff.mpr
      simp only [decide_eq_true_eq]
      exact ⟨fun h i => by cases i; exact h, fun h => h ()⟩
    rw [hu,negate,all_sign]
    norm_num
  refine ⟨sign,sign_flip,?_⟩
  rw [product_test]
  simp [b,negate,all_sign]

end Mettapedia.Combinatorics.WitnessRigidity.BlockChoice
