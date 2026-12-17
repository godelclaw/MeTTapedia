import Mettapedia.Combinatorics.WitnessRigidity.TriadFrame

/-!
# Normalizing one independent triangle
-/

open Finset Module
namespace Mettapedia.Combinatorics.WitnessRigidity
namespace Triad

open Lift

variable {X Y : Type*} [AddCommGroup X] [Module F X] [AddCommGroup Y] [Module F Y]
  {q : X → Y} {E : X}
variable {V : Type*} [AddCommGroup V] [Module F V]

namespace Reader
variable (d : Reader q E V) {x y z : X}

theorem three (p : Free (d.axis x) (d.axis y) (d.axis z))
    (hx : q x = 0) (hy : q y = 0) (hz : q z = 0)
    (xy : q (x+y) = 0) (xz : q (x+z) = 0) (yz : q (y+z) = 0) :
    Frame d {x,y,z} := by
  constructor
  · intro a h; simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at h
    rcases h with rfl|rfl|rfl <;> assumption
  · intro a h b g n
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at h g
    rcases h with rfl|rfl|rfl <;> rcases g with rfl|rfl|rfl <;> first
      | exact False.elim (n rfl)
      | assumption
      | rw [add_comm]; assumption
  intro u v
  rcases p.avoid u v with a|a|a
  · exact ⟨x,by simp,a⟩
  · exact ⟨y,by simp,a⟩
  exact ⟨z,by simp,a⟩

theorem anchors (p : Free (d.axis x) (d.axis y) (d.axis z))
    (hx : q x = 0) (hy : q y = 0) (hz : q z = 0)
    (xy : Can q E (x+y)) (xz : Can q E (x+z)) (yz : Can q E (y+z))
    (xyz : Can q E (x+y+z)) :
    ∃ (a : F) (e : q (-(a • E)) = 0),
      Frame (d.rebase a e) {x+a • E,y+a • E,z+a • E} := by
  obtain ⟨a,e,u,v,w⟩ := d.pivot p hx hy hz xy xz yz xyz
  have t (r s : X) : move q (a • E) (r+a • E+(s+a • E)) = q (r+s+a • E) := by
    unfold move; congr 1; abel
  refine ⟨a,e,(d.rebase a e).three ?_ ?_ ?_ ?_ ?_ ?_ ?_⟩
  · rwa [d.rebase_axis,d.rebase_axis,d.rebase_axis]
  · simpa [move]
  · simpa [move]
  · simpa [move]
  · rwa [t]
  · rwa [t]
  rwa [t]

end Reader

end Triad
end Mettapedia.Combinatorics.WitnessRigidity
