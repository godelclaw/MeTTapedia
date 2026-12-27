import Mettapedia.Combinatorics.WitnessRigidity.SchurDoubleVary

/-!
# There is at most one pair of positions with any repeated factor
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.SchurCode
open Finset Submodule Module
open scoped Classical
noncomputable section

variable {I : Type*} {A B C D E H S T U : Code I} {x y z f g w v l r : I → ℚ}
variable {s t u : Finset I} {i j k o : I}
variable [Fintype I]

theorem Shortest.same_block (p : Shortest o w A B C D E)
    (h : Collision A s) (k : Collision A t) (f : Free B s) (g : Free B t ∨ Free C t) :
    s = t := by
  by_contra ne
  have d := h.disjoint k p ne
  let u := (s ∪ t)ᶜ
  have m : o ∈ u := mem_compl.mpr fun e => (mem_union.mp e).elim
    (fun z => ordinary_iff.mp (h.sub p.a z) rfl) (fun z => ordinary_iff.mp (k.sub p.a z) rfl)
  have size : 8 ≤ u.card := by
    have e := card_add_card_compl (s ∪ t)
    rw [card_union_of_disjoint d,h.two,k.two,p.equalities.1] at e
    unfold u
    omega
  have b := p.swap.survive m size
  have c := p.left.swap.survive m size
  have ds : Disjoint s u := disjoint_left.mpr fun _ l r => mem_compl.mp r (mem_union_left _ l)
  have dt : Disjoint t u := disjoint_left.mpr fun _ l r => mem_compl.mp r (mem_union_right _ l)
  have cmp := (p.merge h (.inl f)).two (p.merge k g) p.b.full p.c.full
    p.rotate.pair_connected d ds dt
  rw [h.two,k.two,p.rotate.pair_rank] at cmp
  omega

theorem Shortest.same_vary (p : Shortest o w A B C D E)
    (h : Collision A s) (k : Collision A t) (f : Free B s) : s = t := by
  rcases p.varies k with g | g | g | g
  · exact p.same_block h k f (.inl g)
  · exact p.same_block h k f (.inr g)
  · exact p.right.same_block h k f (.inr g)
  exact p.last.right.same_block h k f (.inr g)

theorem Shortest.same (p : Shortest o w A B C D E)
    (h : Collision A s) (k : Collision A t) : s = t := by
  rcases p.varies h with f | f | f | f
  · exact p.same_vary h k f
  · exact p.left.same_vary h k f
  · exact p.right.left.same_vary h k f
  exact p.last.right.left.same_vary h k f

theorem Shortest.shared_pair (p : Shortest o w A B C D E)
    (h : Collision A s) (k : Collision B t) : s = t := by
  rcases pair_cases _ h.two B with f | g
  · rcases pair_cases _ k.two A with a | l
    · exact p.left.swap.same (p.fixed h f) (p.swap.fixed k a)
    exact p.same h l
  exact p.swap.same g k

end

end Mettapedia.Combinatorics.WitnessRigidity.SchurCode
