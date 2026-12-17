import Mettapedia.Combinatorics.WitnessRigidity.EnergyGroups

/-!
# From a shared witness to a family of input maps

Group witnesses by the linear functional that they add to the
vector of input quadratics.
-/

open Finset Module
namespace Mettapedia.Combinatorics.WitnessRigidity
namespace Energy

open Lift

variable {I X Y Z : Type*} [AddCommGroup X] [Module F X] [AddCommGroup Y] [Module F Y]
  [AddCommGroup Z] [Module F Z] {Q : X × Z → Y}

def mixed (h : Quadratic Q) : Z →ₗ[F] X →ₗ[F] Y where
  toFun z := h.lin (0,z) ∘ₗ LinearMap.inl F X Z
  map_add' a b := by
    ext x
    change polar Q (0,a+b) (x,0) = polar Q (0,a) (x,0) + polar Q (0,b) (x,0)
    simpa using h.left (0,a) (0,b) (x,0)
  map_smul' t a := by
    ext x
    change polar Q (0,t • a) (x,0) = t • polar Q (0,a) (x,0)
    rw [symmetric,symmetric (q := Q) (0,a)]
    simpa only [Prod.smul_mk,smul_zero,Quadratic.lin_apply] using
      map_smul (h.lin (x,0)) t (0,a)

def system (h : Quadratic Q) (g : LinearMap.range (mixed h)) (x : X) :=
  Q (x,0) + g.val x

def lookup (Q : X × Z → Y) (z : Z) := Q 0 - Q (0,z)

theorem reduce (h : Quadratic Q) (x : X) (z : Z) :
    Q (x,z) = 0 ↔ system h ((mixed h).rangeRestrict z) x = lookup Q z := by
  change _ ↔ Q (x,0) + polar Q (0,z) (x,0) = Q 0 - Q (0,z)
  have e : (0,z) + (x,0) = (x,z) := by simp
  unfold polar
  rw [e,← sub_eq_zero (a := Q (x,0) + _)]
  abel_nf

theorem system_quad (h : Quadratic Q) (g : LinearMap.range (mixed h)) : Quadratic (system h g) := by
  intro u v w
  have e := h (u,0) (v,0) (w,0)
  simp only [polar,Prod.mk_add_mk,zero_add] at e
  simp only [system,polar,map_add,map_zero,Prod.mk_zero_zero]
  linear_combination (norm := abel) e

end Energy
end Mettapedia.Combinatorics.WitnessRigidity
