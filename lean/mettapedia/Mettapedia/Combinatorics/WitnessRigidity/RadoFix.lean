import Mettapedia.Combinatorics.WitnessRigidity.RadoTight

/-!
# An exact extension test for one more prescribed choice
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.Rado
open scoped Classical
open Finset Module
variable {I V : Type*} {K : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V] [DecidableEq I]

def fix (A : I → Set V) (i : I) (v : V) : I → Set V :=
  fun j => if j = i then {v} else A j

variable {A : I → Set V} {s : Finset I} {i : I} {v : V}

omit [FiniteDimensional K V] in
theorem unchanged (K : Type*) [Field K] [Module K V]
    (A : I → Set V) (v : V) (n : i ∉ s) : hull K (fix A i v) s = hull K A s := by
  refine le_antisymm (hull_le K (Subset.refl _) ?_) (hull_le K (Subset.refl _) ?_) <;>
    intro j h <;> simp [fix,show j ≠ i by rintro rfl; contradiction]

omit [FiniteDimensional K V] in
theorem after (K : Type*) [Field K] [Module K V] (A : I → Set V) (v : V) (n : i ∉ s) :
    hull K (fix A i v) (insert i s) = hull K A s ⊔ Submodule.span K {v} := by
  have ins : insert i s = s ∪ {i} := by ext; simp
  rw [ins,hull_union,unchanged _ _ _ n]
  have small : hull K (fix A i v) {i} = Submodule.span K {v} := by
    unfold hull
    congr 1
    ext w
    simp [fix]
  rw [small]

theorem Enough.fresh (h : Enough K A) (n : i ∉ s) (tight : size K A s = #s) :
    ∃ v ∈ A i, v ∉ hull K A s := by
  by_contra! e
  have m : hull K A (insert i s) ≤ hull K A s := by
    apply Submodule.span_le.mpr
    rintro u ⟨j,l,w⟩
    rcases mem_insert.mp l with rfl|a
    · exact e _ w
    exact hull_mem K a w
  have le : size K A (insert i s) ≤ size K A s := Submodule.finrank_mono m
  have z := h (insert i s)
  rw [card_insert_of_notMem n] at z
  omega

theorem Enough.fix_iff (h : Enough K A) (n : i ∉ s) (tight : size K A s = #s)
    (largest : ∀ t : Finset I, i ∉ t → size K A t = #t → t ⊆ s) :
    Enough K (fix A i v) ↔ v ∉ hull K A s := by
  constructor
  · intro a m
    have z := a (insert i s)
    rw [size,after _ _ _ n,sup_eq_left.mpr
      ((Submodule.span_singleton_le_iff_mem ..).mpr m),card_insert_of_notMem n] at z
    unfold size at tight
    omega
  intro m t
  by_cases a : i ∈ t
  swap
  · rw [size,unchanged _ _ _ a]
    exact h t
  let u := t.erase i
  have r : i ∉ u := notMem_erase _ _
  have f : t = insert i u := (insert_erase a).symm
  rw [f,card_insert_of_notMem r,size,after _ _ _ r]
  apply Nat.succ_le_of_lt
  have up : hull K A u ≤ hull K A u ⊔ Submodule.span K {v} := le_sup_left
  apply lt_of_le_of_ne ((h u).trans (Submodule.finrank_mono up))
  intro e
  have eq : hull K A u = hull K A u ⊔ Submodule.span K {v} :=
    Submodule.eq_of_le_of_finrank_le up (e.ge.trans (h u))
  have sub := largest u r (le_antisymm ((Submodule.finrank_mono up).trans e.ge) (h u))
  exact m ((hull_le K sub (A := A) (B := A) (fun _ _ => Set.Subset.rfl))
    ((Submodule.span_singleton_le_iff_mem ..).mp (sup_eq_left.mp eq.symm)))

theorem Enough.freeze [Fintype I] (h : Enough K A) (i : I) :
    ∃ v ∈ A i, Enough K (fix A i v) := by
  obtain ⟨s,n,t,l⟩ := h.largest i
  obtain ⟨v,a,b⟩ := h.fresh n t
  exact ⟨v,a,(h.fix_iff n t l).mpr b⟩

end Mettapedia.Combinatorics.WitnessRigidity.Rado
