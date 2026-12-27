import Mettapedia.Combinatorics.WitnessRigidity.ForestCutDifference
import Mettapedia.Combinatorics.WitnessRigidity.ForestCutWidth

/-!
# Full binary rank, full width and absence of cycles are equivalent
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.ForestCut
open Finset DynamicCover Profile Priced SpokeFit MenuForce BinaryGrid
open scoped Classical

variable {V : Type} [Fintype V] {E : V → V → Prop}
variable (sym : Std.Symm E) (irr : ∀ i, ¬E i i) (a b : ℕ)

theorem Circuit.loss (h : Circuit E) {K : Type*} [Field K] (zero : (2:K) = 0) :
    (corona E sym irr a b).cost K < 2^Fintype.card V := by
  apply lt_of_le_of_ne (limit sym irr a b zero)
  intro eq
  obtain ⟨y,proper,two⟩ := all_lists sym irr a b zero eq (fun _ => 2)
  obtain ⟨_,_,_,hf,nz,off⟩ := h.witness zero proper two
  rw [cost] at eq
  exact (BinaryGrid.strict zero hf nz off).ne eq

theorem no_cycle (sym : Std.Symm E) (irr : ∀ i, ¬E i i) : Forest E ↔ ¬Circuit E := by
  constructor
  · intro h bad
    exact (bad.loss sym irr 0 0 (by decide : (2:ZMod 2) = 0)).ne
      (h.binary sym irr 0 0 (by decide))
  exact fun h => by_contra fun bad => h (circuit bad sym irr)

theorem binary_iff {K : Type*} [Field K] (zero : (2:K) = 0) :
    (corona E sym irr a b).cost K = 2^Fintype.card V ↔ Forest E :=
  ⟨fun eq => (no_cycle sym irr).mpr fun h => (h.loss sym irr a b zero).ne eq,
    fun h => h.binary sym irr a b zero⟩

theorem ordered_iff {P : Type*} [LinearOrder P]
    (p : ((corona E sym irr a b).A → Colour) → P) :
    width (corona E sym irr a b).relation (fixed p) univ = 2^Fintype.card V ↔ Forest E := by
  refine ⟨fun eq => ?_,fun h => h.ordered sym irr a b _⟩
  apply (binary_iff sym irr a b (by decide : (2:ZMod 2) = 0)).mp
  apply le_antisymm (limit sym irr a b (by decide))
  rw [← eq]
  exact ordered_bound (fits_table _ _) p

theorem free_iff_forest :
    freeWidth (corona E sym irr a b).relation univ = 2^Fintype.card V ↔ Forest E :=
  ordered_iff sym irr a b (fun _ => (0:ℕ))

theorem determination_iff {K : Type*} [Field K] (zero : (2:K) = 0)
    (sym : Std.Symm E) (irr : ∀ i, ¬E i i) : Determines K (Proper E) ↔ Forest E := by
  rw [← determined zero,← cost sym irr 0 0,binary_iff sym irr 0 0 zero]

end Mettapedia.Combinatorics.WitnessRigidity.ForestCut
