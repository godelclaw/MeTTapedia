import MettapediaFourColor.FanHoleSite

/-!
# Cyclic choice of the root of a fan hole

Rotating an actual root only reindexes its ordered boundary. The fan
operation may therefore choose its root geometrically without changing
the supply obligation that the neighbours are all distinct.
-/

namespace FourColor.FanHoleSite

open Mettapedia.GraphTheory.FourColor FanHoleStar

noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  (R : RotationSystem V E) (d : R.D)

theorem hex_neighbour_rotated (period : (R.rho ^ 6) d = d) (i : Fin 6) :
    neighbour (n := 6) R (R.rho d) i = neighbour (n := 6) R d (i+1) := by
  simp only [pow_succ,Equiv.Perm.mul_apply,pow_zero,Equiv.Perm.one_apply] at period
  fin_cases i <;> simp [neighbour,reverse,spoke,pow_succ,period]

theorem hex_boundary_of_rotated (period : (R.rho ^ 6) d = d)
    (distinct : Function.Injective (neighbour (n := 6) R (R.rho d))) :
    Function.Injective (neighbour (n := 6) R d) := by
  intro i j same
  have shifted : neighbour (n := 6) R (R.rho d) (i-1) =
      neighbour (n := 6) R (R.rho d) (j-1) := by
    rw [hex_neighbour_rotated R d period,hex_neighbour_rotated R d period,
      sub_add_cancel,sub_add_cancel]
    exact same
  have addBack := congrArg (fun x : Fin 6 => x+1) (distinct shifted)
  simpa only [sub_add_cancel] using addBack

end
end FourColor.FanHoleSite
