import Mettapedia.Combinatorics.WitnessRigidity.TriadReader

/-!
# A triangle of independent readings allows a change of origin
-/

open Finset Module
namespace Mettapedia.Combinatorics.WitnessRigidity
namespace Triad

open Lift

variable {X Y : Type*} [AddCommGroup X] [Module F X] [AddCommGroup Y] [Module F Y]
  {q : X → Y} {E : X}
variable {V : Type*} [AddCommGroup V] [Module F V]

def Free (x y z : V) := ∀ a b c : F, a • x + b • y + c • z = 0 →
  a = 0 ∧ b = 0 ∧ c = 0

def Duo (x y z : V) := ∀ a b c : F, a • x + b • y + c • z = 0 → b = 0 ∧ c = 0

def Outside (x y z : V) := ∀ a b c : F, a • x + b • y + c • z = 0 → c = 0

omit [Module F X] in
theorem fourth_root {x y z p : X} (h : Quadratic q) (e : q 0 = 0)
    (hx : q x = 0) (hy : q y = 0) (hz : q z = 0)
    (xy : q (x+y+p) = 0) (xz : q (x+z+p) = 0) (yz : q (y+z+p) = 0)
    (xyz : q (x+y+z+(p+p)) = 0) : q (p+p) = 0 := by
  have t : q (x+y+z+(p+p)) = q (p+p) +
      (q (x+y+p)+q (x+z+p)+q (y+z+p)) - (q p+q p+q p) := by
    simp only [sum_value e,h.left,h x p p,h y p p,h z p p,hx,hy,hz]
    abel
  rw [xy,xz,yz,xyz,triple (q p),add_zero,add_zero,add_zero,sub_zero] at t
  exact t.symm

namespace Reader
variable (d : Reader q E V)

theorem pivot {x y z : X} (p : Free (d.axis x) (d.axis y) (d.axis z))
    (hx : q x = 0) (hy : q y = 0) (hz : q z = 0)
    (xy : Can q E (x+y)) (xz : Can q E (x+z)) (yz : Can q E (y+z))
    (xyz : Can q E (x+y+z)) :
    ∃ a : F, q (-(a • E)) = 0 ∧ q (x+y+a • E) = 0 ∧
      q (x+z+a • E) = 0 ∧ q (y+z+a • E) = 0 := by
  obtain ⟨a,u⟩ := xy
  obtain ⟨b,v⟩ := xz
  obtain ⟨c,w⟩ := yz
  obtain ⟨t,f⟩ := xyz
  obtain ⟨r,s,l⟩ := p _ _ _ (d.triangle hx hy hz u v w f)
  have bc : b = c := by linear_combination s - r
  have ab : a = b := by linear_combination l - s
  subst c b
  rw [show t = a+a by linear_combination r,add_smul] at f
  refine ⟨a,?_,u,v,w⟩
  rw [← twice]
  exact fourth_root d.quad d.zero hx hy hz u v w f

end Reader

end Triad
end Mettapedia.Combinatorics.WitnessRigidity
