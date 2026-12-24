import MettapediaFourColor.LocalPortTwoRegions

/-!
# Choosing the cut from the two distances

Rotate in either order of the two sixes. Two even runs of fives
pair away. Two odd runs admit 565. In the mixed case the odd
run supplies either the three fives of 5556 or the single five
of 656. No colouring is inspected to make this choice.
-/
namespace FourColor.Augment.Local.Port.Wheel.TwoRuns
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open ExceptionalCoreOrientation ExceptionalOverlap EvenWheelBoundaryReading
open FourColor.Augment.Local.Port.Dual RimWord
open Fin.NatCast
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
attribute [local instance] Classical.propDecidable
set_option maxSynthPendingDepth 10

theorem choose {N k : ℕ} (ge : 2 ≤ k) (le : k + 2 ≤ N) :
    (Even N ∧ k % 2 = 1) ∨ (∃ a, Shape N a (a + k)) ∨ ∃ a, Shape N a (a + (N - k)) := by
  have two {j : ℕ} (e : 2 ≤ j) (q : j % 2 = 0) : ∃ t, j = 2 + 2 * t :=
    ⟨j / 2 - 1,by omega⟩
  have mix {j : ℕ} (l : 2 ≤ j) (e : j + 2 ≤ N) (p : j % 2 = 1)
      (q : (N - j) % 2 = 0) :
      (∃ a, Shape N a (a + j)) ∨ ∃ a, Shape N a (a + (N - j)) := by
    by_cases one : N - j = 2
    · right
      refine ⟨0,?_⟩
      convert Shape.single (j / 2) using 1 <;> omega
    left
    refine ⟨3,?_⟩
    convert Shape.triple (j / 2) ((N - j) / 2 - 2) using 1 <;> omega
  by_cases f : k % 2 = 1
  · by_cases s : (N - k) % 2 = 1
    · exact .inl ⟨Nat.even_iff.mpr (by omega),f⟩
    exact .inr (mix ge le f (by omega))
  right
  by_cases s : (N - k) % 2 = 1
  · have e := (mix (j := N - k) (by omega) (by omega) s (by omega)).symm
    rwa [show N - (N - k) = k by omega] at e
  obtain ⟨r,hr⟩ := two ge (by omega)
  obtain ⟨t,ht⟩ := two (j := N - k) (by omega) (by omega)
  left
  refine ⟨1,?_⟩
  convert Shape.flanks r t using 1 <;> omega

variable {n : ℕ}

def marking (k : ℕ) : Finset (Index n) :=
  Finset.univ.filter fun i => i.val < k ∧ i.val % 2 = 1 ∨ k < i.val ∧ i.val % 2 = 0

theorem matching {k : ℕ} (even : Even (n + 5)) (odd : k % 2 = 1) (le : k < n + 5) :
    (∀ i ∈ marking (n := n) k, i + 1 ∉ marking k) ∧
    ∀ i : Index n, (i ∈ marking k ∨ i - 1 ∈ marking k) ↔ ¬ (i.val = 0 ∨ i.val = k) := by
  have parity := Nat.even_iff.mp even
  simp only [marking,Finset.mem_filter,Finset.mem_univ,true_and]
  constructor
  · intro i h
    rw [Fin.val_add,Fin.val_one',Nat.add_mod_mod,Nat.mod_eq_of_lt (by omega)]
    omega
  intro i
  by_cases hi : i = 0
  · subst i
    have e : (0 - 1 : Index n).val = n + 4 := by
      rw [zero_sub,Fin.val_neg,Fin.val_one]
      simp
    rw [e,Fin.val_zero]
    omega
  rw [Fin.val_sub_one_of_ne_zero hi]
  have z : i.val ≠ 0 := fun h => hi (Fin.ext h)
  omega

end
end FourColor.Augment.Local.Port.Wheel.TwoRuns
