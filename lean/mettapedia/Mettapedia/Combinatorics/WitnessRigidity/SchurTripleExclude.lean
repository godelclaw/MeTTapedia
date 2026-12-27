import Mettapedia.Combinatorics.WitnessRigidity.SchurTripleMerge

/-!
# No direction occurs three times
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.SchurCode
open Finset Submodule Module
open scoped Classical
noncomputable section

variable {I : Type*} {A B C D E H S T U : Code I} {x y z f g w v l r : I → ℚ}
variable {s t u : Finset I} {i j k o : I}
variable [Fintype I]

theorem Shortest.triple_low (p : Shortest o w A B C D E) (hi : i ≠ o)
    (three : (Cell A i).card = 3) : dim (B*C) (Cell A i) ≤ 2 := by
  by_contra! h
  exact p.no_full_triple hi three (le_antisymm (dim_card _ _) (by omega))

theorem Shortest.no_triple (p : Shortest o w A B C D E) (hi : i ≠ o)
    (three : (Cell A i).card = 3) : False := by
  have b := p.triple_low hi three
  have d := p.right.left.last.right.triple_low hi three
  have f := p.free hi
  unfold Free dim at f
  rw [part_mul,three] at f
  have bd := p.right.triple_low hi three
  have be := p.last.right.triple_low hi three
  have cd := p.left.right.triple_low hi three
  have ce := p.left.last.right.triple_low hi three
  unfold dim at bd be cd ce
  rw [part_mul] at bd be cd ce
  rcases part_factor p.b.one p.c.one b with l | l <;>
    rcases part_factor p.d.one p.e.one d with r | r <;> rw [l,r] at f <;> omega

theorem Shortest.double (p : Shortest o w A B C D E) (i : I) : (Cell A i).card ≤ 2 := by
  by_cases same : i = o
  · subst i
    have sub : Cell A o ⊆ {o} := by
      intro j hj
      exact mem_singleton.mpr (by_contra fun ne => p.a.distinct ne (mem_cell.mp hj).symm)
    exact (card_le_card sub).trans (by simp)
  have size := p.shape.three (ordinary_iff.mpr same)
  exact Nat.le_of_lt_succ (lt_of_le_of_ne size (p.no_triple same))

theorem Shortest.survive (p : Shortest o w A B C D E) (ho : o ∈ s) (large : 8 ≤ s.card) :
    3 ≤ dim A s := by
  by_contra! low
  have st : s.erase o ⊆ Ordinary o := erase_subset_erase _ (subset_univ _)
  have le := p.shape.capacity st (by rw [insert_erase ho]; omega) (fun j _ => p.double j)
  rw [card_erase_of_mem ho] at le
  omega

end

end Mettapedia.Combinatorics.WitnessRigidity.SchurCode
