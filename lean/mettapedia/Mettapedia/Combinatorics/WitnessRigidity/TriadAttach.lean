import Mettapedia.Combinatorics.WitnessRigidity.TriadPlane
import Mettapedia.Combinatorics.WitnessRigidity.TriadRebase

/-!
# Removing pair corrections by testing one more site
-/

open Finset Module
namespace Mettapedia.Combinatorics.WitnessRigidity
namespace Triad

open Lift

variable {X Y : Type*} [AddCommGroup X] [Module F X] [AddCommGroup Y] [Module F Y]
  {q : X → Y} {E : X}
variable {V : Type*} [AddCommGroup V] [Module F V]

omit [Module F X] [Module F Y] in
theorem adjacent {x y : X} (e : q 0 = 0) (hx : q x = 0) (hy : q y = 0) :
    q (x+y) = 0 ↔ polar q x y = 0 := by rw [sum_value e,hx,hy,zero_add,zero_add]

omit [Module F X] [Module F Y] in
theorem rectangle {x y z : X} (h : Quadratic q) (e : q 0 = 0) (hy : q y = 0)
    (hz : q z = 0) (yz : q (y+z) = 0) (xy : q (x+y) = 0) (xz : q (x+z) = 0)
    (xyz : q (x+y+z) = 0) : q x = 0 := by
  rw [sum_value e,hy,hz,zero_add,zero_add] at yz
  rw [sum_value e,hy,add_zero] at xy
  rw [sum_value e,hz,add_zero] at xz
  rw [sum_value e,sum_value e x y,h.left,hy,hz,yz,add_zero,add_zero,add_zero,xy,zero_add] at xyz
  rwa [xyz,add_zero] at xz

namespace Reader
variable (d : Reader q E V) {x y z : X}

theorem close (p : Outside (d.axis x) (d.axis y) (d.axis z))
    (hx : q x = 0) (hy : q y = 0) (hz : q z = 0)
    (xz : q (x+z) = 0) (yz : q (y+z) = 0)
    (xy : Can q E (x+y)) (xyz : Can q E (x+y+z)) : q (x+y) = 0 := by
  obtain ⟨a,u⟩ := xy
  obtain ⟨t,f⟩ := xyz
  have r := p _ _ _ (d.triangle hx hy hz u (b := 0) (c := 0)
    (by simpa) (by simpa) f)
  simp only [sub_zero] at r
  rw [r,zero_smul,add_zero,sum_value d.zero,hz,add_zero,d.quad.left,
    (adjacent d.zero hx hz).mp xz,(adjacent d.zero hy hz).mp yz,add_zero,add_zero] at f
  exact f

theorem attach (p : Duo (d.axis x) (d.axis y) (d.axis z))
    (hx : q x = 0) (hy : q y = 0) (hz : q z = 0)
    (yz : q (y+z) = 0) (xy : Can q E (x+y)) (xz : Can q E (x+z))
    (xyz : Can q E (x+y+z)) : ∃ t : F,
      q (x+t • E) = 0 ∧ q (x+t • E+y) = 0 ∧ q (x+t • E+z) = 0 := by
  obtain ⟨a,u⟩ := xy
  obtain ⟨b,v⟩ := xz
  obtain ⟨t,w⟩ := xyz
  obtain ⟨r,s⟩ := p _ _ _ (d.triangle hx hy hz u v (c := 0) (by simpa) w)
  rw [sub_zero] at r s
  rw [← sub_eq_zero.mp r,add_right_comm] at u
  rw [← sub_eq_zero.mp s,add_right_comm] at v
  rw [add_right_comm _ z,add_right_comm x y] at w
  exact ⟨t,rectangle d.quad d.zero hy hz yz u v w,u,v⟩

end Reader

end Triad
end Mettapedia.Combinatorics.WitnessRigidity
