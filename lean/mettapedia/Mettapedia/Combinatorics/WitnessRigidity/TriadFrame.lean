import Mettapedia.Combinatorics.WitnessRigidity.TriadAttach

/-!
# Three independent anchors remove the shifts from a whole family
-/

open Finset Module
namespace Mettapedia.Combinatorics.WitnessRigidity
namespace Triad

open Lift

variable {X Y : Type*} [AddCommGroup X] [Module F X] [AddCommGroup Y] [Module F Y]
  {q : X → Y} {E : X}
variable {V : Type*} [AddCommGroup V] [Module F V]

structure Frame (d : Reader q E V) (A : Set X) : Prop where
  live : ∀ x ∈ A, q x = 0
  flat : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → q (x+y) = 0
  wide : ∀ u v : V, ∃ x ∈ A, Outside u v (d.axis x)

def Near (q : X → Y) (A : Set X) (x : X) := q x = 0 ∧ ∀ a ∈ A, q (x+a) = 0

namespace Frame
variable {d : Reader q E V} {A : Set X} (p : Frame d A)
include p

theorem pair (u : V) : ∃ y ∈ A, ∃ z ∈ A, y ≠ z ∧ Duo u (d.axis y) (d.axis z) := by
  obtain ⟨y,a,f⟩ := p.wide u u
  obtain ⟨z,b,g⟩ := p.wide u (d.axis y)
  refine ⟨y,a,z,b,fun h => ?_,duo f g⟩
  subst z
  exact (outside.mp g) ⟨0,1,by simp⟩

theorem normalize (x : X) (ok : q x = 0)
    (edge : ∀ a ∈ A, Can q E (x+a))
    (triple : ∀ a ∈ A, ∀ b ∈ A, a ≠ b → Can q E (x+a+b)) :
    ∃ t : F, Near q A (x+t • E) := by
  obtain ⟨y,a,z,b,n,r⟩ := p.pair (d.axis x)
  obtain ⟨t,h,u,v⟩ := d.attach r ok (p.live y a) (p.live z b) (p.flat y a z b n)
    (edge y a) (edge z b) (triple y a z b n)
  refine ⟨t,h,fun w c => ?_⟩
  by_cases wy : w = y
  · exact wy.symm ▸ u
  by_cases wz : w = z
  · exact wz.symm ▸ v
  obtain ⟨k,l,ne,j,tall⟩ : ∃ k ∈ A, w ≠ k ∧ q (x+t • E+k) = 0 ∧
      Outside (d.axis x) (d.axis w) (d.axis k) := by
    rcases r.other (d.axis w) with g|g
    · exact ⟨y,a,wy,u,g⟩
    exact ⟨z,b,wz,v,g⟩
  apply d.close (z := k) (by rwa [d.fixed]) h (p.live w c) (p.live k l) j (p.flat w c k l ne)
  · rw [add_right_comm]; exact (edge w c).move t
  rw [add_right_comm x _ w,add_right_comm _ _ k]
  exact (triple w c k l ne).move t

theorem force {x y : X} (u : Near q A x) (v : Near q A y)
    (xy : Can q E (x+y)) (triple : ∀ a ∈ A, Can q E (x+y+a)) : q (x+y) = 0 := by
  obtain ⟨a,h,o⟩ := p.wide (d.axis x) (d.axis y)
  exact d.close o u.1 v.1 (p.live _ h) (u.2 _ h) (v.2 _ h) xy (triple _ h)

end Frame

end Triad
end Mettapedia.Combinatorics.WitnessRigidity
