import Mathlib.GroupTheory.Perm.Cycle.Type

/-!
# Reversing the indexing of a finite permutation

A finite permutation and its inverse have the same cycle type. Conjugacy
therefore supplies an index equivalence reversing their steps. This changes
only the names of ports; it asserts no symmetry of a cap or its colouring.
-/
namespace FourColor.CyclicBoundaryIndex
open Equiv Equiv.Perm

noncomputable section
variable {I : Type*} [Fintype I] [DecidableEq I] (c : Perm I)

theorem exists_reverse : ∃ e : Perm I, ∀ i, e (c.symm i) = c (e i) := by
  have conjugate : IsConj c⁻¹ c := isConj_iff_cycleType_eq.mpr (cycleType_inv c)
  obtain ⟨e,equal⟩ := _root_.isConj_iff.mp conjugate
  refine ⟨e,fun i => ?_⟩
  have step := congrArg (fun p : Perm I => p (e i)) equal
  simpa only [Perm.mul_apply,Perm.inv_def,Equiv.symm_apply_apply] using step

def reverse : Perm I := Classical.choose (exists_reverse c)

theorem reverse_step (i : I) : reverse c (c.symm i) = c (reverse c i) :=
  Classical.choose_spec (exists_reverse c) i

end
end FourColor.CyclicBoundaryIndex
