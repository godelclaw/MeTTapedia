import Mettapedia.Combinatorics.WitnessRigidity.BalancedCoverStep

/-!
# Extending a pair of interval partitions preserves its balance conditions
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.BalancedCover
open Finset IntervalBoxes CubePrice
open scoped Classical

variable {U V : Type*} [Fintype U] [Fintype V] {A B : Select U}

omit [Fintype U] in
theorem any_more (x : U ⊕ Bool → Bool) :
    any x ↔ any (rest x) ∨ x (.inr false) = true ∨ x (.inr true) = true := by
  constructor
  · rintro ⟨i|v,h⟩
    · exact .inl ⟨i,h⟩
    cases v
    · exact .inr (.inl h)
    exact .inr (.inr h)
  rintro (⟨i,h⟩|h|h)
  · exact ⟨.inl i,h⟩
  · exact ⟨.inr false,h⟩
  exact ⟨.inr true,h⟩

theorem next (h : Pair A B) : Pair (high A B) (low A B) := by
  refine ⟨upper h.first h.second,lower h.first h.second,?_,?_,?_,?_⟩
  · intro x
    have a := h.high (rest x)
    have b := h.low (rest x)
    cases t : x (.inr true) <;> simp [high,t,gap_extend,grade] <;> omega
  · intro x
    have a := h.high (rest x)
    have b := h.low (rest x)
    cases s : x (.inr false) <;> cases t : x (.inr true) <;>
      simp [low,s,t,gap_extend,grade] <;> omega
  · intro x
    have a := h.high (rest x)
    have b := h.low (rest x)
    rw [any_more,h.covers]
    cases s : x (.inr false) <;> cases t : x (.inr true) <;>
      simp [high,low,s,t,gap_extend,grade] <;> omega
  intro x
  have a := h.unique (rest x)
  cases s : x (.inr false) <;> cases t : x (.inr true) <;>
    simp [high,low,s,t,gap_extend,grade] <;> omega

theorem start :
    Pair (fun (_ : Unit → Bool) _ => none) (fun x => fixed x) := by
  constructor
  · exact ⟨fun _ _ => .inl rfl,fun _ _ _ => rfl⟩
  · exact ⟨fun x => (fits_fixed x x).mpr rfl,
      fun x y h => by rw [(fits_fixed x y).mp h]⟩
  · intro x
    simp [gap,grade]
  · intro x
    cases a : x () <;> simp [gap,grade,fixed,a]
  · intro x
    cases a : x () <;> simp [gap,grade,fixed,any,a]
  intro x
  simp [gap,grade]

end Mettapedia.Combinatorics.WitnessRigidity.BalancedCover
