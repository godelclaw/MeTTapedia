import MettapediaFourColor.MatchedWheelOccurrence

/-!
# Alternating ports at every even wheel width

The actual cyclic indices partition into independent alternate positions
and shared free positions. These arithmetic laws hold at every width at
least six; no finite list of wheel widths is supplied.
-/
namespace FourColor.EvenWheelAlternatingPorts

open SimpleGraph
open Fin.NatCast Fin.CommRing

def selected (m : ℕ) : Finset (Fin (2 * m + 6)) := Finset.univ.filter (fun i => i.val % 2 = 0)

def freeIndex (m : ℕ) (i : Fin (2 * m + 6)) : Fin (2 * m + 6) :=
  if i ∈ selected m then i - 1 else i

theorem toggle (m : ℕ) (i : Fin (2 * m + 6)) :
    i + 1 ∈ selected m ↔ i ∉ selected m := by
  simp only [selected,Finset.mem_filter,Finset.mem_univ,true_and]
  rw [Fin.val_add,Fin.val_one]
  have bound := i.isLt
  by_cases wrap : i.val + 1 < 2 * m + 6
  · rw [Nat.mod_eq_of_lt wrap]
    omega
  · have last : i.val + 1 = 2 * m + 6 := by omega
    rw [last,Nat.mod_self]
    omega

theorem selected_next (m : ℕ) (i : Fin (2 * m + 6)) (member : i ∈ selected m) :
    i + 1 ∉ selected m := fun other => (toggle m i).mp other member

theorem selected_previous (m : ℕ) (i : Fin (2 * m + 6)) (member : i ∈ selected m) :
    i - 1 ∉ selected m := by
  have notPrevious := (toggle m (i - 1)).mp (by simpa only [sub_add_cancel] using member)
  exact notPrevious

theorem partition (m : ℕ) (i : Fin (2 * m + 6)) :
    (i ∈ selected m ∧ i - 1 = freeIndex m i) ∨
      (i - 1 ∈ selected m ∧ i = freeIndex m i) := by
  by_cases member : i ∈ selected m
  · exact Or.inl ⟨member,by simp only [freeIndex,ite_eq_left member]⟩
  · have previous : i - 1 ∈ selected m := by
      by_contra absent
      have next := (toggle m (i - 1)).mpr absent
      exact member (by simpa only [sub_add_cancel] using next)
    exact Or.inr ⟨previous,by simp only [freeIndex,ite_eq_right member]⟩

theorem free_outside (m : ℕ) (i : Fin (2 * m + 6)) : freeIndex m i ∉ selected m := by
  by_cases member : i ∈ selected m
  · rw [freeIndex,ite_eq_left member]
    exact selected_previous m i member
  · simpa only [freeIndex,ite_eq_right member] using member

theorem nonadjacent (m : ℕ) (i : Fin (2 * m + 6)) (first : i ∈ selected m)
    (j : Fin (2 * m + 6)) (second : j ∈ selected m) : ¬ (cycleGraph (2 * m + 6)).Adj i j := by
  intro edge
  rcases cycleGraph_adj.mp edge with forward | backward
  · have index : i = j + 1 := by
      simpa only [add_comm] using sub_eq_iff_eq_add.mp forward
    exact selected_next m j second (index ▸ first)
  · have index : j = i + 1 := by
      simpa only [add_comm] using sub_eq_iff_eq_add.mp backward
    exact selected_next m i first (index ▸ second)

theorem paired (m : ℕ) (i : Fin (2 * m + 6)) (unselected : i ∉ selected m) :
    freeIndex m i = freeIndex m (i + 1) := by
  rw [freeIndex,ite_eq_right unselected,freeIndex,ite_eq_left ((toggle m i).mpr unselected)]
  exact (add_sub_cancel_right i 1).symm

theorem free_odd (m : ℕ) (i : Fin (2 * m + 6)) :
    ∃ j : Fin (m + 3), freeIndex m i = ⟨2 * j.val + 1,by omega⟩ := by
  have notEven := free_outside m i
  simp only [selected,Finset.mem_filter,Finset.mem_univ,true_and] at notEven
  have bound := (freeIndex m i).isLt
  let j : Fin (m + 3) := ⟨(freeIndex m i).val / 2,by omega⟩
  refine ⟨j,Fin.ext ?_⟩
  dsimp only [j]
  omega

end FourColor.EvenWheelAlternatingPorts
