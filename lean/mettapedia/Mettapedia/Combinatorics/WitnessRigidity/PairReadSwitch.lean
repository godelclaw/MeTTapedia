import Mettapedia.Combinatorics.WitnessRigidity.PairReadMatched
import Mettapedia.Combinatorics.WitnessRigidity.CircuitDepth

/-!
# A ternary dependence gives a switch on the Boolean cube

The two inputs have identical sketches but different membership
of the specified coordinate. Only the chosen set of columns moves.
-/

open Finset Module
namespace Mettapedia.Combinatorics.WitnessRigidity
namespace PairRead

open Observation

variable {I V : Type*} [DecidableEq I] [AddCommGroup V] [Module F V]
  {a : I → V} {A B : Finset I} {i j : I}

def sketch (a : I → V) (x : Finset I) := ∑ i ∈ x, a i

omit [Module F V] in
theorem sketch_union (a : I → V) (d : Disjoint A B) :
    sketch a (A ∪ B) = sketch a A + sketch a B :=
  sum_union d

theorem difference {v : V} (h : v ∈ space F a A) :
    ∃ U ⊆ A, ∃ W ⊆ A, sketch a U - sketch a W = v := by
  obtain ⟨S,sub,c,q⟩ := (Submodule.mem_span_image_iff_exists_fun F).mp h
  let T (b : F) := (univ.filter fun z : S => c z = b).image Subtype.val
  have inside (b : F) : T b ⊆ A := by
    intro i hi
    obtain ⟨j,_,rfl⟩ := mem_image.mp hi
    exact sub j.property
  have value (b : F) : sketch a (T b) = ∑ z : S, if c z = b then a z.val else 0 := by
    unfold sketch T
    rw [sum_image (Set.injOn_of_injective Subtype.val_injective),sum_filter]
  refine ⟨_,inside 1,_,inside (-1),?_⟩
  rw [value,value,← sum_sub_distrib,← q]
  apply sum_congr rfl
  intro z _
  have split3 : ∀ t : F, t = 0 ∨ t = 1 ∨ t = -1 := by decide
  rcases split3 (c z) with e|e|e <;> simp [e,show (1:F) ≠ -1 by decide,show (-1:F) ≠ 1 by decide]

theorem switch (m : i ∈ A) (h : a i ∈ space F a (A.erase i)) :
    ∃ u : Bool → Finset I, (∀ t, u t ⊆ A) ∧ (∀ t, i ∈ u t ↔ t = true) ∧
      sketch a (u false) = sketch a (u true) := by
  obtain ⟨U,sub,W,p,e⟩ := difference h
  have ni : i ∉ U := fun hi => notMem_erase i A (sub hi)
  have nw : i ∉ W := fun hi => notMem_erase i A (p hi)
  refine ⟨fun t => if t then insert i W else U,?_,?_,?_⟩
  · intro t
    dsimp only
    split
    · exact insert_subset_iff.mpr ⟨m,p.trans (erase_subset ..)⟩
    exact sub.trans (erase_subset ..)
  · intro t; cases t <;> simp [ni]
  change sketch a U = sketch a (insert i W)
  rw [sketch,sketch,sum_insert nw]
  exact sub_eq_iff_eq_add.mp e

end PairRead
end Mettapedia.Combinatorics.WitnessRigidity
