import Mettapedia.Combinatorics.WitnessRigidity.TwinGrid

/-!
# Every index has a different central value
-/

open Finset Module
namespace Mettapedia.Combinatorics.WitnessRigidity
namespace Twin

open Lift

variable {X Y Z : Type*} [Fintype X] [Fintype Z] [AddCommGroup Y]
  {P S : Z → X → Y} {C : Z → Y}

structure Rows (P S : Z → X → Y) : Prop where
  row : ∀ t, ∃ z, P z t = 0
  col : ∀ t, ∃ z, S z t = 0
  single : ∀ z w, Function.Injective (fun t => P z t - S w t)

abbrev ArrayOf (P S : Z → X → Y) :=
  Grid (fun z t => P z t = 0) (fun z t => S z t = 0)

theorem Rows.fill (r : Rows P S) (n : Fintype.card Z * Fintype.card Z ≤ Fintype.card X) :
    Nonempty (ArrayOf P S) := by
  refine grid r.row r.col (fun z w a b i j k l => r.single z w ?_) n
  dsimp
  rw [i,j,k,l]

omit [Fintype X] [Fintype Z] in
theorem Rows.inj (r : Rows P S) (g : ArrayOf P S)
    (test : ∀ z w, C z = C w → ∀ t, P z t + S z t = P w t + S w t) :
    Function.Injective C := by
  intro z w e
  have v := test z w e (g.cell (w,z))
  have a : P z (g.cell (w,z)) - S w (g.cell (w,z)) = 0 := by
    rw [g.col w z,g.row w z,add_zero,zero_add] at v
    exact sub_eq_zero.mpr v
  have b : g.cell (z,w) = g.cell (w,z) := by
    apply r.single z w
    dsimp
    rw [g.row,g.col,sub_self,a]
  exact (Prod.mk.inj (g.cell.injective b)).1

end Twin
end Mettapedia.Combinatorics.WitnessRigidity
