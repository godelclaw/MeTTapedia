import Mettapedia.Combinatorics.WitnessRigidity.SchurCutExtension

/-!
# Multiplication adds the numbers of positions that can be excluded
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.SchurCode
open Finset Submodule Module
open scoped Classical
noncomputable section

variable {I : Type*} {A B C S T U : Code I} {x y z f g : I → ℚ}
variable {s t u : Finset I} {i j k o : I}
variable [Fintype I]

/-- Every subset of at most k+1 sites in t is independent. -/
def General (A : Code I) (t : Finset I) (k : ℕ) :=
  ∀ s ⊆ t, s.card ≤ k+1 → Free A s

variable {m n : ℕ}

theorem General.pick (h : General A t n) (st : s ⊆ t) (small : s.card ≤ n)
    (hi : i ∈ t) (out : i ∉ s) : Detect A s i := by
  have b := h _ (insert_subset hi st) (by rw [card_insert_of_notMem out]; omega)
  simpa only [erase_insert out] using b.pick (mem_insert_self _ _)

theorem general_of_pick (h : ∀ s ⊆ t, s.card ≤ n → ∀ i ∈ t, i ∉ s → Detect A s i) :
    General A t n := by
  intro u sub size
  apply free_iff.mpr
  intro i hi
  exact h _ ((erase_subset _ _).trans sub) (by rw [card_erase_of_mem hi];omega)
    _ (sub hi) (notMem_erase i u)

theorem General.mul (a : General A t m) (b : General B t n) : General (A*B) t (m+n) := by
  apply general_of_pick
  intro s st size i hi out
  obtain ⟨u,us,count⟩ := exists_subset_card_eq (s := s) (min_le_left s.card m)
  have ss : s \ u ⊆ s := sdiff_subset
  have a₀ := a.pick (us.trans st) (by omega) hi (fun h => out (us h))
  have b₀ := b.pick (ss.trans st) (by rw [card_sdiff_of_subset us];omega)
    hi (fun h => out (ss h))
  exact (a₀.mul b₀).shrink (by
    intro x hx
    by_cases h : x ∈ u
    · exact mem_union_left _ h
    exact mem_union_right _ (mem_sdiff.mpr ⟨hx,h⟩))

omit [Fintype I] in
theorem General.sub (a : General A t n) (st : s ⊆ t) : General A s n :=
  fun _ us => a _ (us.trans st)

theorem General.lower (a : General A t n) (size : n+1 ≤ s.card) (st : s ⊆ t) :
    n+1 ≤ dim A s := by
  obtain ⟨v,hv,eq⟩ := exists_subset_card_eq size
  have le := dim_mono A hv
  rwa [a _ (hv.trans st) eq.le,eq] at le

theorem General.square (a : General A t 2) : General (A*A) t 4 := a.mul a

theorem General.cube (a : General A t 2) : General (A*A*A) t 6 := a.square.mul a

end

end Mettapedia.Combinatorics.WitnessRigidity.SchurCode
