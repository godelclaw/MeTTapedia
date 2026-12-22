import Mathlib.Data.Set.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Algebra.Group.Basic

/-!
# Counting ordered pairs in disjoint difference classes

Fixing the difference leaves the first coordinate available to record
information. The zero class can always be filled by the whole diagonal.
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.Tally
open Finset
variable {Y T : Type*} [AddCommGroup Y] [Fintype T]
  {A : Set Y} {δ : T → Y} {S : T → Set Y}

theorem pairs (fin : A.Finite) (inj : Function.Injective δ)
    (inside : ∀ t, ∀ y ∈ S t, y ∈ A ∧ y + δ t ∈ A) :
    (∑ t, (S t).ncard) ≤ A.ncard ^ 2 := by
  let X := Σ t, ↥(S t)
  let f (z : X) := (z.2.val,z.2.val + δ z.1)
  have ok : Set.range f ⊆ A ×ˢ A := by
    rintro _ ⟨z,rfl⟩
    exact inside _ _ z.2.property
  have one : Function.Injective f := by
    rintro ⟨i,x⟩ ⟨j,y⟩ h
    obtain ⟨u,v⟩ := Prod.mk.inj h
    change x.val = y.val at u
    change x.val + δ i = y.val + δ j at v
    rw [u] at v
    obtain rfl := inj (add_left_cancel v)
    rw [Subtype.ext u]
  have small : ∀ t, Finite ↥(S t) := fun t =>
    (fin.subset (fun y hy => (inside t y hy).1)).to_subtype
  have b := Set.ncard_le_ncard ok (fin.prod fin)
  simpa only [Set.ncard_range_of_injective one,X,Nat.card_sigma,Nat.card_coe_set_eq,
    Set.ncard_prod,pow_two] using b

theorem diagonal (fin : A.Finite) (inj : Function.Injective δ)
    (inside : ∀ t, ∀ y ∈ S t, y ∈ A ∧ y + δ t ∈ A)
    {o : T} (z : δ o = 0) :
    (∑ t, (S t).ncard) + A.ncard ≤ A.ncard ^ 2 + (S o).ncard := by
  classical
  let U (t : T) := if t = o then A else S t
  have e : ∀ t, ∀ y ∈ U t, y ∈ A ∧ y + δ t ∈ A := by
    intro t y h
    by_cases v : t = o
    · subst t; simpa [U,z] using h
    exact inside t y (by simpa [U,v] using h)
  have a := pairs fin inj e
  have h : ∑ t, (U t).ncard = ∑ t ∈ univ.erase o, (S t).ncard + A.ncard := by
    rw [← sum_erase_add _ _ (mem_univ o)]
    congr 1
    · exact sum_congr rfl fun t ht => by simp [U,(mem_erase.mp ht).1]
    simp [U]
  rw [h] at a
  rw [← sum_erase_add _ (fun t => (S t).ncard) (mem_univ o)]
  omega

end Mettapedia.Combinatorics.WitnessRigidity.Tally
