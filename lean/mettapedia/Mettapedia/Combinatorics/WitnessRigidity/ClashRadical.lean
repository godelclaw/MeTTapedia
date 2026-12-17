import Mettapedia.Combinatorics.WitnessRigidity.ClashKernel

/-!
# The radical and the affine set supporting a family of sums
-/

open Finset Module
namespace Mettapedia.Combinatorics.WitnessRigidity
namespace Clash

open Lift

open Energy
variable {X Y : Type*} [AddCommGroup X] [Module F X] [AddCommGroup Y] [Module F Y]
  {Q : X × Y → F}

def second (q : Quadratic Q) : Y →ₗ[F] Y →ₗ[F] F where
  toFun d := q.lin (0,d) ∘ₗ LinearMap.inr F X Y
  map_add' a b := by
    refine LinearMap.ext fun y => ?_
    change polar Q (0,a+b) (0,y) = polar Q (0,a) (0,y) + polar Q (0,b) (0,y)
    simpa using q.left (0,a) (0,b) (0,y)
  map_smul' t a := by
    refine LinearMap.ext fun y => ?_
    change polar Q (0,t • a) (0,y) = t • polar Q (0,a) (0,y)
    rw [symmetric,symmetric (q := Q) (0,a)]
    simpa only [Prod.smul_mk,smul_zero,Quadratic.lin_apply] using
      map_smul (q.lin (0,y)) t (0,a)

abbrev radical (q : Quadratic Q) := LinearMap.ker (second q)

def readX (q : Quadratic Q) : X →ₗ[F] Vec (radical q) :=
  LinearMap.pi fun d => q.lin (0,d.val) ∘ₗ LinearMap.inl F X Y

def offset (q : Quadratic Q) : Vec (radical q) :=
  fun d => Q (0,d.val) - Q (0,-d.val)

def family (Q : X × Y → F) (x : X) (y : Y) := Q (x,y)

def delta (q : Quadratic Q) (x : X) (d : Y) :=
  Q (0,d) - Q (0,-d) - q.lin (0,d) (x,0)

theorem delta_add (q : Quadratic Q) (x : X) (a b : Y) :
    delta q x (a+b) = delta q x a + delta q x b := by
  have v := q.neg (0,a) (0,b)
  rw [symmetric] at v
  have t := q.neg (0,-b) (0,a)
  rw [symmetric (q := Q) (0,-b) (-(0,a))] at t
  have u := q.left (0,a) (0,b) (x,0)
  simp only [delta,Quadratic.lin_apply]
  simp only [Prod.neg_mk,neg_zero,Prod.mk_add_mk,zero_add] at u v t
  rw [u]
  unfold polar at v t
  simp only [Prod.mk_add_mk,zero_add,neg_add] at v t ⊢
  linear_combination (norm := abel) v - t

theorem delta_eq (q : Quadratic Q) (x : X) (d a : Y) :
    family Q x (a+d) - family Q x (a-d) = delta q x d - second q d a := by
  have t := difference q (0,d) (x,a)
  have e : (x,a) = (x,0)+(0,a) := by simp
  rw [LinearMap.neg_apply] at t
  conv at t => rhs; arg 2; rw [e,map_add]
  simp only [Prod.mk_add_mk,Prod.mk_sub_mk,Prod.neg_mk,neg_zero,add_zero,sub_zero] at t
  unfold family
  rw [t]
  change _ = _ - q.lin (0,d) (0,a)
  unfold delta
  abel

end Clash
end Mettapedia.Combinatorics.WitnessRigidity
