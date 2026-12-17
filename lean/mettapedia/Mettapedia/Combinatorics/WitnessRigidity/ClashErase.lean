import Mettapedia.Combinatorics.WitnessRigidity.ClashSize

/-!
# The rank forced by one legal collision

At each site in the direction support, send the initial letter to zero.
A coefficient of one erases the letter and minus one negates it. Both
moves preserve legality, but erasing any active letter makes its partner
illegal.
-/

open Finset Module
namespace Mettapedia.Combinatorics.WitnessRigidity
namespace Clash

open Lift

open Palette

variable {I Y : Type*} [AddCommGroup Y] [Module F Y] {P : Input I → Y}
  {p : Input I} {d : Vec I}

abbrev active (d : Vec I) := {i : I // d i ≠ 0}

def eraseAt (p : Input I) (d : Vec I) : Vec (active d) →ₗ[F] Input I where
  toFun t := (fun i => if h : d i ≠ 0 then -(t ⟨i,h⟩ * p.1 i) else 0,
    fun i => if h : d i ≠ 0 then -(t ⟨i,h⟩ * p.2 i) else 0)
  map_add' a b := by
    refine Prod.ext ?_ ?_ <;> funext i <;> by_cases z : d i = 0 <;>
      simp [z,add_mul] <;> exact add_comm ..
  map_smul' t a := by
    refine Prod.ext ?_ ?_ <;> funext i <;> by_cases z : d i = 0 <;>
      simp [z,mul_assoc]

theorem erase_valid (g : Valid p.1 p.2) (t : Vec (active d)) :
    Valid (p + eraseAt p d t).1 (p + eraseAt p d t).2 := by
  intro i
  by_cases z : d i = 0
  · simpa [eraseAt,z] using g i
  have a (x y r : F) (e : x = 0 → y = 0) : x + -(r*x) = 0 → y + -(r*y) = 0 := by
    revert x y r
    decide
  simpa [eraseAt,z] using a _ _ (t ⟨i,z⟩) (g i)

theorem erase_bad (t : Vec (active d)) (i : active d) (v : t i = 1) :
    ¬ Valid (p + eraseAt p d t + rise d).1 (p + eraseAt p d t + rise d).2 := by
  intro g
  have e := g i.val
  obtain ⟨j,h⟩ := i
  simp [eraseAt,rise,h,v] at e

theorem translate (q : Quadratic P)
    (c : P p = P (p + rise d)) (u : Input I) (z : q.lin (rise d) u = 0) :
    P (p+u) = P (p+u+rise d) := by
  rw [Quadratic.lin_apply,symmetric] at z
  have e := q.left p u (rise d)
  rw [z,add_zero] at e
  unfold polar at e
  rw [← c] at e
  exact (sub_eq_zero.mp (by linear_combination (norm := abel) e :
    P (p+u+rise d) - P (p+u) = 0)).symm

end Clash
end Mettapedia.Combinatorics.WitnessRigidity
