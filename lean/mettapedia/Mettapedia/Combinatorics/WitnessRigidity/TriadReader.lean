import Mettapedia.Combinatorics.WitnessRigidity.TriadLimited

/-!
# Reading pair and triple shifts by the polar at the correcting direction
-/

open Finset Module
namespace Mettapedia.Combinatorics.WitnessRigidity
namespace Triad

open Lift

variable {X Y : Type*} [AddCommGroup X] [Module F X] [AddCommGroup Y] [Module F Y]
  {q : X → Y} {E : X}
variable {V : Type*} [AddCommGroup V] [Module F V]

structure Reader (q : X → Y) (E : X) (V : Type*) [AddCommGroup V] [Module F V] where
  quad : Quadratic q
  zero : q 0 = 0
  out : Y →ₗ[F] V
  erase : ∀ t : F, out (q (t • E)) = 0

def Can (q : X → Y) (E x : X) := ∃ t : F, q (x+t • E) = 0

omit [Module F Y] in
theorem Can.move {x : X} (h : Can q E x) (t : F) : Can q E (x+t • E) := by
  obtain ⟨s,a⟩ := h
  exact ⟨s-t,by rw [add_assoc,← add_smul,add_sub_cancel,a]⟩

namespace Reader
variable (d : Reader q E V)

def axis : X →ₗ[F] V := d.out.comp (d.quad.lin E)

theorem direct (x : X) (t : F) :
    d.out (q (x+t • E)) = d.out (q x) + t • d.axis x := by
  rw [sum_value d.zero,map_add,map_add,d.erase,add_zero]
  change d.out (q x) + d.out (d.quad.lin x (t • E)) = _
  rw [map_smul,map_smul,Quadratic.lin_apply,symmetric]
  rfl

theorem axis_zero : d.axis E = 0 := by
  have t := d.direct E 1
  rw [show E+(1:F) • E = (1+1:F) • E by simp [add_smul],d.erase,one_smul,
    show d.out (q E) = 0 by simpa using d.erase 1,zero_add] at t
  exact t.symm

theorem fixed (x : X) (t : F) : d.axis (x+t • E) = d.axis x := by
  rw [map_add,map_smul,d.axis_zero,smul_zero,add_zero]

theorem triangle {x y z : X} {a b c t : F} (hx : q x = 0) (hy : q y = 0) (hz : q z = 0)
    (xy : q (x+y+a • E) = 0) (xz : q (x+z+b • E) = 0)
    (yz : q (y+z+c • E) = 0) (xyz : q (x+y+z+t • E) = 0) :
    (t-a-b) • d.axis x + (t-a-c) • d.axis y + (t-b-c) • d.axis z = 0 := by
  have i := d.direct (x+y) a
  have j := d.direct (x+z) b
  have k := d.direct (y+z) c
  have p := d.direct (x+y+z) t
  rw [xy,map_zero] at i
  rw [xz,map_zero] at j
  rw [yz,map_zero] at k
  rw [xyz,map_zero] at p
  simp only [sum_value d.zero,d.quad.left,hx,hy,hz,zero_add,add_zero,map_add,
    smul_add] at i j k p
  simp only [sub_smul]
  have e := congrArg₂ (· - ·) p (congrArg₂ (· + ·) (congrArg₂ (· + ·) i j) k)
  simp only [zero_add,sub_zero] at e
  rw [e]
  abel

end Reader

end Triad
end Mettapedia.Combinatorics.WitnessRigidity
