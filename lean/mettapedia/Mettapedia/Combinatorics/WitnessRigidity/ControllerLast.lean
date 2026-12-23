import Mettapedia.Combinatorics.WitnessRigidity.ControllerRun

/-!
# The last use of the largest action

On the run receiving one persistent report, consider the final occurrence
of the cell maximum before the first empty population. The population
just before it must be the singleton maximum. Just afterwards every lower
bit in the cell is possible. Thus both sides must pay for a full countdown
on the smaller cell.
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.Contingent.Countdown
open Finset Controller Function
variable {M I : Type*} [LinearOrder I] {u : Finset I} {m : M}
  (f : M → M) (act : M → I)

theorem final_visit (ne : u.Nonempty) (ends : ∃ n, run f act u u m n = ∅) :
    let a := u.max' ne
    ∃ j k : ℕ, act (f^[j] m) = a ∧
      run f act (u.erase a) (u.erase a) m j = ∅ ∧
      run f act (u.erase a) (u.erase a) (f (f^[j] m)) k = ∅ ∧
      ∀ i < k, act (f^[i] (f (f^[j] m))) ≠ a := by
  classical
  let a := u.max' ne
  have ha : a ∈ u := max'_mem _ _
  let n := Nat.find ends
  have finish : run f act u u m n = ∅ := Nat.find_spec ends
  let J := (range n).filter (fun j => act (f^[j] m) = a)
  have ex : J.Nonempty := by
    obtain ⟨j,lt,h⟩ := hit f act ha ha finish
    exact ⟨j,mem_filter.mpr ⟨mem_range.mpr lt,h⟩⟩
  let j := J.max' ex
  have hj : j ∈ J := max'_mem _ _
  have lt : j < n := mem_range.mp (mem_filter.mp hj).1
  have eq : act (f^[j] m) = a := (mem_filter.mp hj).2
  let k := n-(j+1)
  have len : n = j+1+k := by omega
  have avoid : ∀ i < k, act (f^[i] (f (f^[j] m))) ≠ a := by
    intro i hi same
    have mem : i+(j+1) ∈ J := by
      refine mem_filter.mpr ⟨mem_range.mpr (by omega),?_⟩
      rwa [iterate_add_apply,iterate_succ_apply']
    have bound : i+(j+1) ≤ j := le_max' _ _ mem
    omega
  have post : run f act u (run f act u u m (j+1)) (f (f^[j] m)) k = ∅ := by
    rw [len,run_add,iterate_succ_apply'] at finish
    exact finish
  have gone : a ∉ run f act u u m (j+1) := by
    intro mem
    have persists := stays f act ha mem avoid
    rw [post] at persists
    exact notMem_empty _ persists
  have only : ∀ x ∈ run f act u u m j, x = a := by
    intro x hx
    by_contra diff
    have xu := run_subset f act (u := u) Subset.rfl m j hx
    have xa : x < a := lt_of_le_of_ne (le_max' _ _ xu) diff
    apply gone
    rw [run_last,eq]
    exact mem_advance.mpr ⟨ha,x,hx,.inr (.inl ⟨xa,rfl⟩)⟩
  have before : a ∈ run f act u u m j := by
    obtain ⟨x,hx⟩ := nonempty_iff_ne_empty.mpr (Nat.find_min ends lt)
    exact only x hx ▸ hx
  refine ⟨j,k,eq,?_,?_,avoid⟩
  · apply eq_empty_of_forall_notMem
    intro x hx
    have first := run_subset f act Subset.rfl m j hx
    have also := run_mono f act (erase_subset a u) (erase_subset a u) m j hx
    exact (mem_erase.mp first).1 (only x also)
  · refine run_restrict f act (erase_subset a u) ?_ post
    rw [run_last,eq]
    intro x hx
    obtain ⟨diff,xu⟩ := mem_erase.mp hx
    exact mem_advance.mpr ⟨xu,a,before,.inr (.inr ⟨rfl,lt_of_le_of_ne (le_max' _ _ xu) diff⟩)⟩

end Mettapedia.Combinatorics.WitnessRigidity.Contingent.Countdown
