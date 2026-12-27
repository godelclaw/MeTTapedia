import Mettapedia.Combinatorics.WitnessRigidity.SchurDoubleSimple

/-!
# Ranks of pairs on three and four sites
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.SchurCode
open Finset Submodule Module
open scoped Classical
noncomputable section

variable {I : Type*} {A B C D E H S T U : Code I} {x y z f g w v l r : I → ℚ}
variable {s t u : Finset I} {i j k o : I}
variable [Fintype I]

theorem Shortest.common (p : Shortest o w A B C D E) (size : 4 ≤ s.card) :
    ∃ t ⊆ s, 3 ≤ t.card ∧ Set.InjOn (column A) t ∧ Set.InjOn (column B) t := by
  have large (i : I) : 3 ≤ (s.erase i).card := by
    by_cases hi : i ∈ s
    · rw [card_erase_of_mem hi]; omega
    rw [erase_eq_of_notMem hi]; omega
  by_cases col : ∃ t, Collision A t
  · obtain ⟨t,h⟩ := col
    obtain ⟨i,m⟩ := card_pos.mp (by rw [h.two]; decide : 0 < t.card)
    exact ⟨_,erase_subset i s,large i,p.delete_one h m s⟩
  by_cases col' : ∃ t, Collision B t
  · obtain ⟨t,h⟩ := col'
    obtain ⟨i,m⟩ := card_pos.mp (by rw [h.two]; decide : 0 < t.card)
    exact ⟨_,erase_subset i s,large i,(p.swap.delete_one h m s).symm⟩
  exact ⟨s,Subset.rfl,by omega,(no_collision p.a.one (not_exists.mp col)).injOn,
    (no_collision p.b.one (not_exists.mp col')).injOn⟩

theorem Shortest.four_rank (p : Shortest o w A B C D E) (size : 4 ≤ s.card) :
    3 ≤ dim (A*B) s := by
  obtain ⟨t,st,card,a,b⟩ := p.common size
  have g := (general_one p.a.one a).mul (general_one p.b.one b)
  exact (g.lower card Subset.rfl).trans (dim_mono _ st)

theorem Shortest.three_rank (p : Shortest o w A B C D E) (size : 3 ≤ s.card) :
    2 ≤ dim (A*B) s := by
  obtain ⟨i,hi⟩ := card_pos.mp (show 0 < s.card by omega)
  obtain ⟨j,hj,out⟩ := left_over (s := s) (t := Cell A i) (lt_of_le_of_lt (p.double i) size)
  exact (dim_of_diff p.a.one hi hj (mt mem_cell.mpr out)).trans (dim_bound (left_sub p.b.one A) _)

end

end Mettapedia.Combinatorics.WitnessRigidity.SchurCode
