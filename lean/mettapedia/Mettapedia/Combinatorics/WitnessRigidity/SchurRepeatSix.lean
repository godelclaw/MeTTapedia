import Mettapedia.Combinatorics.WitnessRigidity.SchurRepeatLocal

/-!
# Every pair in a shortest five-factor relation has rank at least six
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.SchurCode
open Finset Submodule Module
open scoped Classical
noncomputable section

variable {I : Type*} {A B C D E H S T U : Code I} {x y z f g w v l r : I → ℚ}
variable {s t u : Finset I} {i j k o : I}
variable [Fintype I]

theorem Shortest.shared (p : Shortest o w A B C D E)
    (low : Rank (A*B) ≤ 5) (same : Twin A i j) : Twin B i j := by
  by_cases eq : i = j
  · rw [eq]; exact twin_self B j
  have io : i ≠ o := by
    rintro rfl
    exact p.a.distinct (Ne.symm eq) same.symm
  have ra := p.shape.rank
  have rb := p.swap.shape.rank
  have g := growth p.a.full p.pair_connected
  let V := perp w (A*B)
  have orth : Orth w univ (A*B) V := by
    apply Orth.flip
    exact fun _ hx => mem_perp.mp hx
  have le : C*(D*E) ≤ V := fun x hx => mem_perp.mpr (p.two.flip x hx)
  have inc : B*(C*(D*E)) ≤ B*V := by
    apply Submodule.mul_le.mpr
    exact fun _ hx _ hy => mul_mem_mul hx (le hy)
  have tight : Rank B + Rank V = Fintype.card I - 2 := by
    have e : Rank (A*B) + Rank V = Fintype.card I := perp_rank p.ne _
    omega
  have dim_eq := (p.local_ranks orth inc p.pair_connected.right
    (p.pair_connected.perp p.ne) tight io (cell_many same eq)).1
  have z := p.swap.shape.no_local (by omega) (p.a.cell io)
    (by have k := p.shape.size (ordinary_iff.mpr io); omega)
  rw [z] at dim_eq
  exact twin_of_dim p.b.one dim_eq.ge (cell_self A i) (mem_cell.mpr same)

theorem Shortest.six (p : Shortest o w A B C D E) : 6 ≤ Rank (A*B) := by
  by_contra! h
  have e : Aligned A B := fun _ _ =>
    ⟨p.shared (by omega),p.swap.shared (by rw [mul_comm]; omega)⟩
  exact h.not_ge (e.six p.shape p.swap.shape p.left.swap.shape p.d p.e
    p.target p.two p.pair_connected)

theorem Shortest.equalities (p : Shortest o w A B C D E) :
    Fintype.card I = 14 ∧ Rank A = 3 ∧ Rank (B*C) = 6 ∧ Rank (D*E) = 6 ∧
    Rank (A*(B*C)) = 8 := by
  have r := p.shape.rank
  have l := p.rotate.six
  have h := p.rotate.rotate.rotate.six
  have n := p.split.total p.ne
  have cmp := growth p.a.full p.triple_connected
  have cap := p.few
  have size := ordinary_size o
  omega

theorem Shortest.pair_rank (p : Shortest o w A B C D E) : Rank (A*B) = 6 :=
  p.left.swap.equalities.2.2.1

theorem Shortest.ordinary (p : Shortest o w A B C D E) : (Ordinary o).card = 13 := by
  have n := ordinary_size o
  rw [p.equalities.1] at n
  omega

theorem Shortest.repeat (p : Shortest o w A B C D E) (hi : i ≠ o)
    (big : 2 ≤ (Cell A i).card) :
    delta (B*C) (Cell A i) + 1 = dim (B*C) (Cell A i) ∧
    delta (D*E) (Cell A i) + 1 = dim (D*E) (Cell A i) ∧
    dim (B*C) (Cell A i) + dim (D*E) (Cell A i) = (Cell A i).card + 1 := by
  obtain ⟨n,_,l,r,_⟩ := p.equalities
  apply p.local_ranks p.split (by rw [mul_assoc]) p.rotate.pair_connected
    p.rotate.rotate.rotate.pair_connected (by omega) hi big

end

end Mettapedia.Combinatorics.WitnessRigidity.SchurCode
