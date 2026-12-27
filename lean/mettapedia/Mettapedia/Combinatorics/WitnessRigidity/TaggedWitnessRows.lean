import Mettapedia.Combinatorics.WitnessRigidity.TaggedWitnessSum
import Mettapedia.Combinatorics.WitnessRigidity.ProfileGraph

/-!
# Independent row spaces of matrices restricted to disjoint sets of columns
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.TaggedWitness
open Finset Priced
open scoped Classical

variable {W X I K : Type*} [Field K]
variable (M : Matrix W X K) (tag : X → I)

noncomputable def piece (i : I) : Matrix W X K :=
  Matrix.of fun w x => if tag x = i then M w x else 0

def space (M : Matrix W X K) : Submodule K (X → K) :=
  Submodule.span K (Set.range M.row)

theorem row_mem (w : W) : M.row w ∈ space M := Submodule.subset_span ⟨w,rfl⟩

theorem outside (i : I) (x : X) (ne : tag x ≠ i) (f : X → K)
    (hf : f ∈ space (piece M tag i)) : f x = 0 := by
  induction hf using Submodule.span_induction with
  | mem g h =>
    obtain ⟨w,rfl⟩ := h
    simp [Matrix.row,piece,ne]
  | zero => rfl
  | add g h _ _ a b => simp [a,b]
  | smul a g _ h => simp [h]

variable [Fintype I]

noncomputable def join : ((i : I) → space (piece M tag i)) →ₗ[K] (X → K) where
  toFun f := ∑ i, (f i).val
  map_add' f g := by simp [sum_add_distrib]
  map_smul' c f := by simp [Finset.smul_sum]

theorem selected (f : (i : I) → space (piece M tag i)) (x : X) :
    join M tag f x = (f (tag x)).val x := by
  change (∑ i, (f i).val) x = _
  rw [Finset.sum_apply]
  exact sum_eq_single_of_mem _ (mem_univ _) fun j _ ne =>
    outside M tag j x ne.symm _ (f j).property

theorem injective : Function.Injective (join M tag) := by
  intro f g h
  funext i
  apply Subtype.ext
  funext x
  by_cases eq : tag x = i
  · subst i
    rw [← selected,← selected,h]
  rw [outside M tag _ _ eq _ (f i).property,outside M tag _ _ eq _ (g i).property]

theorem contained : space M ≤ LinearMap.range (join M tag) := by
  apply Submodule.span_le.mpr
  rintro _ ⟨w,rfl⟩
  let f := fun i => (⟨_,row_mem (piece M tag i) w⟩ : space (piece M tag i))
  refine ⟨f,?_⟩
  funext x
  rw [selected]
  simp [f,piece,Matrix.row]

end Mettapedia.Combinatorics.WitnessRigidity.TaggedWitness
