import Mettapedia.Combinatorics.WitnessRigidity.SchurDoubleModel

/-!
# Exactly one of the other four factors separates a collision
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.SchurCode
open Finset Submodule Module
open scoped Classical
noncomputable section

variable {I : Type*} {A B C D E H S T U : Code I} {x y z f g w v l r : I → ℚ}
variable {s t u : Finset I} {i j k o : I}
variable [Fintype I]

theorem Collision.pick (h : Collision A s) (p : Shortest o w A B C D E) :
    ∃ i, i ≠ o ∧ s = Cell A i := by
  obtain ⟨i,m⟩ := card_pos.mp (by rw [h.two]; decide : 0 < s.card)
  exact ⟨i,ordinary_iff.mp (h.sub p.a m),h.eq p m⟩

theorem Shortest.varies (p : Shortest o w A B C D E) (h : Collision A s) :
    Free B s ∨ Free C s ∨ Free D s ∨ Free E s := by
  rcases pair_cases _ h.two B with f | b
  · exact .inl f
  rcases pair_cases _ h.two C with f | c
  · exact .inr (.inl f)
  rcases pair_cases _ h.two D with f | d
  · exact .inr (.inr (.inl f))
  rcases pair_cases _ h.two E with f | e
  · exact .inr (.inr (.inr f))
  obtain ⟨i,hi,rfl⟩ := h.pick p
  have eq := p.free hi
  unfold Free dim at eq
  rw [part_mul,part_mul,part_mul,b.part p.b.one,c.part p.c.one,d.part p.d.one,
    one_mul,one_mul,one_mul,h.two] at eq
  exact False.elim (e.not_free (eq.trans h.two.symm))

theorem Shortest.fixed (p : Shortest o w A B C D E) (h : Collision A s)
    (f : Free B s) : Collision C s := by
  obtain ⟨i,hi,rfl⟩ := h.pick p
  have eq := (p.right.repeat hi h.two.ge).2.2
  rw [h.two] at eq
  have le := dim_bound (left_sub p.d.one B) (Cell A i)
  rw [f,h.two] at le
  have cmp := dim_bound (left_sub p.e.one C) (Cell A i)
  exact ⟨h.two,by omega⟩

theorem Shortest.merge (p : Shortest o w A B C D E) (h : Collision A s)
    (f : Free B s ∨ Free C s) : Block w s B C := by
  obtain ⟨i,hi,rfl⟩ := h.pick p
  apply p.block hi h.two.ge
  exact f.elim (fun d => d.up (left_sub p.c.one B)) (fun d => d.up (right_sub p.b.one C))

end

end Mettapedia.Combinatorics.WitnessRigidity.SchurCode
