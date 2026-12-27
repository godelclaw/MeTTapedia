import Mettapedia.Combinatorics.WitnessRigidity.BinaryGridDetermine
import Mathlib.Algebra.Field.ZMod

/-!
# Private leaves preserve the rank of the unpadded table
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.BinaryGrid
open Finset DynamicCover Profile Priced SpokeFit MenuForce Matrix
open scoped Classical

variable {V : Type} [Fintype V] {E : V → V → Prop}
variable (sym : Std.Symm E) (irr : ∀ i, ¬E i i) (a b : ℕ)
variable {K : Type*} [Field K]

theorem cost :
    (corona E sym irr a b).cost K = (table K (accept (Proper E))).rank := by
  let G := corona E sym irr a b
  let A := table K (accept (Proper E))
  let M := table K G.relation
  have eq : M = A.submatrix (trim (a := a)) (trim (a := b)) := by
    ext x y
    change (if (corona E sym irr a b).relation x y then (1:K) else 0) =
      (if Row E (trim (a := a) x) (trim (a := b) y) then 1 else 0)
    rw [propext (corona_row E sym irr a b x y)]
  change M.rank = A.rank
  apply le_antisymm
  · rw [eq]
    exact rank_submatrix_le _ _ _
  have sub := rank_submatrix_le M (pad a) (pad b)
  rw [eq] at sub
  rw [eq]
  exact sub

theorem limit (zero : (2:K) = 0) :
    (corona E sym irr a b).cost K ≤ 2^Fintype.card V := by
  rw [cost]
  exact upper zero _

theorem limit_ordered {P : Type*} [LinearOrder P]
    (p : ((corona E sym irr a b).A → Colour) → P) :
    width (corona E sym irr a b).relation (fixed p) univ ≤ 2^Fintype.card V :=
  (ordered_bound (fits_table (ZMod 2) _) p).trans (limit sym irr a b (by decide : (2:ZMod 2) = 0))

theorem all_lists (zero : (2:K) = 0) (h : (corona E sym irr a b).cost K = 2^Fintype.card V)
    (x : V → Colour) : ∃ y, Row E x y := by
  by_contra! no
  rw [cost,determined zero] at h
  have off (y) (hy : Proper E y) : (∏ i, neq K (x i) (y i)) = 0 := by
    rw [MenuForce.product]
    exact ite_eq_right (fun test => no y ⟨hy,test⟩)
  have impossible := h _ (mask zero x univ) off (fun i => shade (x i) true)
  have diff (i) : shade (x i) true ≠ x i := (shade_range _ _).mpr ⟨_,rfl⟩
  simp [neq,diff] at impossible

end Mettapedia.Combinatorics.WitnessRigidity.BinaryGrid
