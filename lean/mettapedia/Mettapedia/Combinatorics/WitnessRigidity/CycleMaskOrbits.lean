import Mettapedia.Combinatorics.WitnessRigidity.BlockMobiusObserver
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.LinearAlgebra.Matrix.Permanent
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Cycle factors as observable atoms of the moved set
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.CycleMask
open Finset OrderedBlocks BlockMobius Equiv
open scoped Classical

variable {I : Type*} [DecidableEq I] [Fintype I]

noncomputable section

def stable (σ : Perm I) (b : Finset I) := ∀ i ∈ b, σ i ∈ b

def allowed (σ : Perm I) (b : Finset I) := minimum 2 b ∧ stable σ b

theorem atoms {σ : Perm I} (b : Finset I) (e : b ⊆ σ.support) (ne : b.Nonempty) :
    allowed σ b ↔ saturated σ.support σ.cycleOf b := by
  constructor
  · intro h i hi j hj g
    obtain ⟨k,rfl⟩ :=
      ((Perm.sameCycle_iff_cycleOf_eq_of_mem_support (e hi) hj).mpr g.symm).exists_nat_pow_eq
    clear g hj
    induction k with
    | zero => simpa
    | succ k ih =>
      rw [pow_succ',Perm.mul_apply]
      exact h.2 _ ih
  intro h
  have v : stable σ b := fun i hi =>
    h i hi _ (Perm.apply_mem_support.mpr (e hi)) (σ.cycleOf_self_apply i)
  obtain ⟨i,u⟩ := ne
  exact ⟨one_lt_card.mpr ⟨σ i,v i u,i,u,Perm.mem_support.mp (e u)⟩,v⟩

theorem distinct (σ : Perm I) : σ.support.image σ.cycleOf = σ.cycleFactorsFinset := by
  ext c
  constructor
  · intro h
    obtain ⟨i,a,rfl⟩ := mem_image.mp h
    exact Perm.cycleOf_mem_cycleFactorsFinset_iff.mpr a
  intro h
  obtain ⟨x,g,_⟩ := (Perm.mem_cycleFactorsFinset_iff.mp h).1
  have a := Perm.mem_support.mpr g
  exact mem_image.mpr ⟨x,Perm.mem_cycleFactorsFinset_support_le h a,
    (Perm.cycle_is_cycleOf a h).symm⟩

theorem full (σ : Perm I) :
    exactCost (allowed σ) σ.support (signBlock ℤ) = (σ.sign : ℤ) := by
  rw [signed_observer ℤ (atoms (σ := σ)),distinct,Perm.sign_of_cycleType,Perm.sum_cycleType,
    Perm.cycleType_def,Multiset.card_map]
  simp

end

end Mettapedia.Combinatorics.WitnessRigidity.CycleMask
