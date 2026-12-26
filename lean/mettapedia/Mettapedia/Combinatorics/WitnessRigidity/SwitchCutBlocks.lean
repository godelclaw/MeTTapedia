import Mettapedia.Combinatorics.WitnessRigidity.ColourCut
import Mathlib.Data.Matrix.Block

/-!
# Rank accounting for independent cut blocks

Currying the output of a block diagonal map identifies its image
with the product of the component images. Sampling every nonzero
row and column allows repeated or incomplete coordinate lists.
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.SwitchCut
open Matrix Finset
open scoped Classical

variable {I A B K : Type*} [Fintype I] [DecidableEq I] [Fintype B] [Field K]

theorem block_apply (M : I → Matrix A B K) (v : B × I → K) (a : A) (i : I) :
    (blockDiagonal M).mulVecLin v (a,i) = (M i).mulVecLin (fun b => v (b,i)) a := by
  simp [mulVec, dotProduct, Fintype.sum_prod_type, blockDiagonal_apply, ite_mul]

noncomputable def splitRange (M : I → Matrix A B K) :
    LinearMap.range (blockDiagonal M).mulVecLin →ₗ[K]
      (i : I) → LinearMap.range (M i).mulVecLin where
  toFun x i := ⟨fun a => x.val (a,i), by
    obtain ⟨v,hv⟩ := x.property
    refine ⟨fun b => v (b,i),?_⟩
    funext a
    rw [← block_apply, hv]⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem block_rank (M : I → Matrix A B K) :
    (blockDiagonal M).rank = ∑ i, (M i).rank := by
  have bi : Function.Bijective (splitRange M) := by
    constructor
    · intro x y e
      apply Subtype.ext
      funext ⟨a,i⟩
      exact congrArg (fun z => (z i).val a) e
    · intro y
      choose v hv using fun i => (y i).property
      let g : B × I → K := fun p => v p.2 p.1
      refine ⟨⟨(blockDiagonal M).mulVecLin g, g, rfl⟩, ?_⟩
      funext i
      apply Subtype.ext
      funext a
      exact (block_apply M g a i).trans (congrFun (hv i) a)
  exact (LinearEquiv.ofBijective _ bi).finrank_eq.trans (Module.finrank_pi_fintype K)

omit [Fintype I] [DecidableEq I] in
theorem sample {X Y : Type*} [Finite A] [Finite X] [Fintype Y]
    (M : Matrix A B K) (r : X → A) (c : Y → B)
    (rows : ∀ a b, M a b ≠ 0 → ∃ x, r x = a)
    (cols : ∀ a b, M a b ≠ 0 → ∃ y, c y = b) :
    (M.submatrix r c).rank = M.rank := by
  have left : (M.submatrix r id).rank = M.rank := by
    apply ColourCut.sample_rows
    intro a b nz
    obtain ⟨x,e⟩ := rows a b nz
    exact ⟨x,by rw [e]⟩
  let _ := Fintype.ofFinite X
  rw [← left, ← rank_transpose, ← rank_transpose (M.submatrix r id)]
  apply ColourCut.sample_rows (M.submatrix r id)ᵀ c
  intro b x nz
  obtain ⟨y,e⟩ := cols (r x) b nz
  exact ⟨y,by rw [e]⟩

end Mettapedia.Combinatorics.WitnessRigidity.SwitchCut
