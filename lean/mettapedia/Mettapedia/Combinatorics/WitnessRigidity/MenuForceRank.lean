import Mettapedia.Combinatorics.WitnessRigidity.MenuForceCorona
import Mettapedia.Combinatorics.WitnessRigidity.MenuForceInvert

/-!
# Field dependence and a support bound for any price order
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.MenuForce
open Finset DynamicCover Profile Priced SpokeFit
open scoped Classical

variable {V : Type} [Fintype V] {E : V → V → Prop} {s : Finset V}
variable (sym : Std.Symm E) (irr : ∀ i, ¬E i i) (a b : ℕ)

theorem exact_cost {K : Type*} [Field K] (two : (2:K) ≠ 0) :
    (corona E sym irr a b).cost K = hits (Proper E) := by
  apply le_antisymm (corona_cost E sym irr a b K)
  refine full_columns two (corona E sym irr a b).relation (pad a) (pad b) (Proper E) ?_
  intro x y hy
  rw [corona_row]
  exact ⟨fun h => h.2,fun h => ⟨hy,h⟩⟩

theorem Reaches.comparison (h : Reaches E s)
    {P K : Type*} [LinearOrder P] [Field K] (p : ((corona E sym irr a b).A → Colour) → P) :
    2^s.card * (corona E sym irr a b).cost K ≤
      3^s.card * freeWidth (corona E sym irr a b).relation univ ∧
    2^s.card * Priced.width (corona E sym irr a b).relation (fixed p) univ ≤
      3^s.card * freeWidth (corona E sym irr a b).relation univ := by
  have high := ordered_bound (fits_table ℚ (corona E sym irr a b).relation) p (t := univ)
  exact ⟨(Nat.mul_le_mul_left _ (corona_cost E sym irr a b K)).trans (h.leaves sym irr a b),
    (Nat.mul_le_mul_left _ (high.trans (corona_cost E sym irr a b ℚ))).trans
      (h.leaves sym irr a b)⟩

end Mettapedia.Combinatorics.WitnessRigidity.MenuForce
