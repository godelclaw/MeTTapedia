import MettapediaFourColor.LocalPortLevelingRoots

/-!
# Summing all two-colour changes at the same component root
-/
namespace FourColor.Augment.Local.Port.Height
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace Leveling
open Zigzag Rails

def liftBit (c : Ink) : F2 →+ Ink where
  toFun x := if x = 0 then 0 else c
  map_zero' := by simp
  map_add' := (show ∀ z : Ink, ∀ x y : F2,
    (if x+y = 0 then 0 else z) =
    (if x = 0 then 0 else z) + (if y = 0 then 0 else z) by decide +kernel) c

variable {V I : Type} [DecidableEq V] [DecidableEq I] {G : SimpleGraph V}
  {l : List I} {d t : I → F2} {tag : I → V}

theorem cancel (nd : l.Nodup) (eq : ∀ a, tally l tag t a = tally l tag d a)
    (x : V) (c : Ink) :
    ∑ i ∈ l.toFinset, pin (tag i) (liftBit c (t i + d i)) x = 0 := by
  have move (v : I → F2) :
      ∑ i ∈ l.toFinset, (if tag i = x then v i else 0) = tally l tag v x :=
    List.sum_toFinset _ nd
  have e : ∑ i ∈ l.toFinset, (if tag i = x then t i + d i else 0) = 0 := by
    simp only [ite_add_zero,Finset.sum_add_distrib,move,eq]
    exact (by decide +kernel : ∀ u : F2, u+u = 0) _
  rw [← map_zero (liftBit c),← e,_root_.map_sum]
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : tag i = x
  · simp [pin,h]
  simp [pin,h,Ne.symm h]

omit [DecidableEq I] in
theorem supported (S : Finset I) (f : I → Ink) (c : Ink)
    (h : ∀ i, f i = 0 ∨ f i = c) : ∑ i ∈ S, f i = 0 ∨ ∑ i ∈ S, f i = c := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S m ih =>
    rw [Finset.sum_insert m]
    rcases h i with u|u <;> rcases ih with v|v <;> simp [u,v]

omit [DecidableEq V] [DecidableEq I] in
theorem boundary_sum (S : Finset I) {p : I → Sym2 V → Ink} {r : I → V → Ink}
    (h : ∀ i, Boundary G (p i) (r i)) :
    Boundary G (∑ i ∈ S, p i) (∑ i ∈ S, r i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [Boundary]
  | @insert i S m ih =>
    rw [Finset.sum_insert m, Finset.sum_insert m]
    exact (h i).add ih

end Leveling

end
end FourColor.Augment.Local.Port.Height
