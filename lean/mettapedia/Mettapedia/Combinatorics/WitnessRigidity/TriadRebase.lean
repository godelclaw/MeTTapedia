import Mettapedia.Combinatorics.WitnessRigidity.TriadReader

/-!
# A vertical change of origin preserves observable slopes
-/

open Finset Module
namespace Mettapedia.Combinatorics.WitnessRigidity
namespace Triad

open Lift

variable {X Y : Type*} [AddCommGroup X] [Module F X] [AddCommGroup Y] [Module F Y]
  {q : X → Y} {E : X}
variable {V : Type*} [AddCommGroup V] [Module F V]

def move (q : X → Y) (a : X) (x : X) := q (x-a)

omit [Module F X] [Module F Y] in
theorem move_polar (h : Quadratic q) (a v w : X) : polar (move q a) v w = polar q v w := by
  have t := h.left (-a) v w
  simp only [polar,move,sub_eq_add_neg,zero_add] at t ⊢
  rw [add_comm (v+w),← add_assoc,add_comm v (-a),add_comm w (-a)]
  linear_combination (norm := abel) t

omit [Module F X] [Module F Y] in
theorem move_quad (h : Quadratic q) (a : X) : Quadratic (move q a) := by
  intro u v w
  rw [move_polar h,move_polar h,move_polar h,h]

namespace Reader
variable (d : Reader q E V)

def rebase (t : F) (e : q (-(t • E)) = 0) : Reader (move q (t • E)) E V where
  quad := move_quad d.quad _
  zero := by simpa [move]
  out := d.out
  erase u := by rw [move,← sub_smul]; exact d.erase _

theorem rebase_axis (t : F) (e : q (-(t • E)) = 0) (x : X) :
    (d.rebase t e).axis (x+t • E) = d.axis x := by
  change d.out (polar (move q _) E _) = _
  rw [move_polar d.quad]
  exact d.fixed x t

end Reader

omit [Module F Y] in
theorem rebase_pair {x y : X} (u : Can q E (x+y)) (a : F) :
    Can (move q (a • E)) E (x+a • E+(y+a • E)) := by
  obtain ⟨t,p⟩ := u
  refine ⟨t-a,?_⟩
  rw [move,sub_smul,show x+a • E+(y+a • E)+(t • E-a • E)-a • E = x+y+t • E by abel]
  exact p

omit [Module F Y] in
theorem rebase_triple {x y z : X} (u : Can q E (x+y+z)) (a : F) :
    Can (move q (a • E)) E (x+a • E+(y+a • E)+(z+a • E)) := by
  obtain ⟨t,p⟩ := u
  refine ⟨t-a-a,?_⟩
  rw [move,sub_smul,sub_smul,show x+a • E+(y+a • E)+(z+a • E)+
    (t • E-a • E-a • E)-a • E = x+y+z+t • E by abel]
  exact p

end Triad
end Mettapedia.Combinatorics.WitnessRigidity
