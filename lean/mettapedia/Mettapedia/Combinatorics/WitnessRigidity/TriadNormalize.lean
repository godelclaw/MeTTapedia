import Mettapedia.Combinatorics.WitnessRigidity.TriadAnchors

/-!
# Simultaneous normalization outside three sites
-/

open Finset Module
namespace Mettapedia.Combinatorics.WitnessRigidity
namespace Triad

open Lift

variable {X Y : Type*} [AddCommGroup X] [Module F X] [AddCommGroup Y] [Module F Y]
  {q : X → Y} {E : X}
variable {V : Type*} [AddCommGroup V] [Module F V]

namespace Frame

variable {d : Reader q E V} {c : F} {e : q (-(c • E)) = 0} {x y z : X}
    (p : Frame (d.rebase c e) {x+c • E,y+c • E,z+c • E})
include p

theorem single {u : X} (base : q u = 0)
    (ux : Can q E (u+x)) (uy : Can q E (u+y)) (uz : Can q E (u+z))
    (xy : Can q E (u+x+y)) (xz : Can q E (u+x+z)) (yz : Can q E (u+y+z)) :
    ∃ t : F, Near (move q (c • E)) {x+c • E,y+c • E,z+c • E} (u+t • E) := by
  obtain ⟨a,t⟩ := p.normalize (u+c • E) (by simpa [move]) (by
    intro w h
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at h
    rcases h with rfl|rfl|rfl
    · exact rebase_pair ux c
    · exact rebase_pair uy c
    exact rebase_pair uz c) (by
      intro r h s g n
      simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at h g
      rcases h with rfl|rfl|rfl <;> rcases g with rfl|rfl|rfl <;> first
        | exact False.elim (n rfl)
        | apply rebase_triple; assumption
        | rw [add_right_comm]; apply rebase_triple; assumption)
  exact ⟨c+a,by rwa [add_smul,← add_assoc]⟩

theorem both {u v : X} {a b : F}
    (r : Near (move q (c • E)) {x+c • E,y+c • E,z+c • E} (u+a • E))
    (s : Near (move q (c • E)) {x+c • E,y+c • E,z+c • E} (v+b • E))
    (pair : Can q E (u+v)) (hx : Can q E (u+v+x))
    (hy : Can q E (u+v+y)) (hz : Can q E (u+v+z)) :
    move q (c • E) (u+a • E+(v+b • E)) = 0 := by
  apply p.force r s
  · obtain ⟨t,l⟩ := pair
    refine ⟨t+c-a-b,?_⟩
    rw [move,sub_smul,sub_smul,add_smul]
    convert l using 2; abel
  intro w h
  have t (w : X) (k : Can q E (u+v+w)) :
      Can (move q (c • E)) E (u+a • E+(v+b • E)+(w+c • E)) := by
    obtain ⟨t,l⟩ := k
    refine ⟨t-a-b,?_⟩
    rw [move,sub_smul,sub_smul]
    convert l using 2; abel
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at h
  rcases h with rfl|rfl|rfl
  · exact t _ hx
  · exact t _ hy
  exact t _ hz

end Frame

end Triad
end Mettapedia.Combinatorics.WitnessRigidity
