import Mettapedia.Combinatorics.WitnessRigidity.PersistentChoiceAdaptive

/-!
# Equality of selection power allows a change of encoding

A report with two successive descents separated by a rise is possible
with one arbitrary private bit. It cannot itself be produced by one
shared negation.
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.PersistentChoice
open Finset Priced RoundCapacity CoverChoice InversionBatches LexChains
open scoped Classical

variable {X Y W Z : Type*} {k g m n : ℕ} {a : List ℕ}

def alternating (x : Fin 4) : History [1] :=
  join (m := 1) (a := []) (if x.val % 2 = 0 then univ else ∅) ()

theorem hidden_alternating : Read [1] 1 (· ≤ ·) alternating := by
  apply read_of_label
  refine ⟨fun x => x.val % 2, fun _ => Nat.mod_lt _ (by decide), fun x y _ eq => ?_⟩
  dsimp only at eq
  exact le_of_eq (by simp only [alternating, eq])

theorem two_descents : ¬ Early [1] 1 alternating := by
  intro h
  obtain ⟨p,hp,inc⟩ := (early_iff alternating).mp h
  have fall (x y : Fin 4) (lt : x ≤ y) (hi : x.val % 2 = 0) (lo : y.val % 2 ≠ 0) :
      p x < p y := by
    refine lt_of_le_of_ne (inc lt).1 fun eq => ?_
    have bad : front (alternating x) ⊆ front (alternating y) :=
      (le_iff.mp ((inc lt).2 eq)).1
    have inx : (0 : Fin 1) ∈ front (alternating x) := by
      simp only [alternating, ite_eq_left hi]
      exact mem_univ _
    have iny := bad inx
    simp only [alternating, ite_eq_right lo] at iny
    exact notMem_empty _ iny
  have f := fall 0 1 (by decide) (by decide) (by decide)
  have g := fall 2 3 (by decide) (by decide) (by decide)
  have u := (inc (x := 1) (y := 2) (by decide)).1
  have v := hp 3
  omega

end Mettapedia.Combinatorics.WitnessRigidity.PersistentChoice
