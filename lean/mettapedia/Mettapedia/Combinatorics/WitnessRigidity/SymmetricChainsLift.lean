import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Basic

/-!
# Symmetric chains in a Boolean lattice

Label each set by its chain and record the least rank of that chain.
An unused label has empty rank interval. In adjoining a point, extend
each chain at its top and start a second chain on the remaining copies.
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.SymmetricChains
open Finset
open scoped Classical

variable {W I : Type*} {S : Finset W} {f : Finset W → I} {lo : I → ℕ}

/-- Members of a fibre are comparable, with exactly the indicated ranks.
Labels with twice their lower endpoint above the dimension are allowed. -/
structure Symmetric (S : Finset W) (f : Finset W → I) (lo : I → ℕ) : Prop where
  chain : ∀ {x y}, x ⊆ S → y ⊆ S → f x = f y → x.card ≤ y.card → x ⊆ y
  range : ∀ i r, (∃ x ⊆ S, f x = i ∧ x.card = r) ↔ lo i ≤ r ∧ r + lo i ≤ S.card

theorem Symmetric.bounds (h : Symmetric S f lo) {x : Finset W} (sub : x ⊆ S) :
    lo (f x) ≤ x.card ∧ x.card + lo (f x) ≤ S.card :=
  (h.range _ _).mp ⟨x, sub, rfl, rfl⟩

noncomputable def liftLabel (S : Finset W) (a : W) (f : Finset W → I) (lo : I → ℕ)
    (x : Finset W) : I × Bool :=
  let t := x.erase a
  (f t, decide (a ∈ x ∧ t.card + lo (f t) < S.card))

/-- Keep unused indices empty when the ambient rank grows. -/
def liftLow (n : ℕ) (lo : I → ℕ) (u : I × Bool) :=
  if 2 * lo u.1 ≤ n then lo u.1 + u.2.toNat else lo u.1 + 1

theorem old_label (ha : a ∉ S) {x : Finset W} (hx : x ⊆ S) :
    liftLabel S a f lo x = (f x, false) := by
  have ne : a ∉ x := fun h => ha (hx h)
  simp [liftLabel, ne]

theorem new_label (ha : a ∉ S) {x : Finset W} (hx : x ⊆ S) :
    liftLabel S a f lo (insert a x) = (f x, decide (x.card + lo (f x) < S.card)) := by
  have ne : a ∉ x := fun h => ha (hx h)
  simp [liftLabel, erase_insert ne]

theorem lift_chain (h : Symmetric S f lo) {a : W}
    {x y : Finset W} (hx : x ⊆ insert a S) (hy : y ⊆ insert a S)
    (eq : liftLabel S a f lo x = liftLabel S a f lo y) (le : x.card ≤ y.card) :
    x ⊆ y := by
  have sub : ∀ u ⊆ insert a S, u.erase a ⊆ S := by
    intro u hu v hv
    obtain ⟨ne, mem⟩ := mem_erase.mp hv
    exact (mem_insert.mp (hu mem)).resolve_left ne
  have ex := sub _ hx
  have ey := sub _ hy
  have bx := h.bounds ex
  have by' := h.bounds ey
  simp only [liftLabel, Prod.mk.injEq, decide_eq_decide] at eq
  rw [eq.1] at bx
  by_cases ax : a ∈ x
  · have ay : a ∈ y := by
      by_contra ay
      rw [erase_eq_of_notMem ay] at by'
      have lt : (x.erase a).card + lo (f (y.erase a)) < S.card := by
        rw [erase_eq_of_notMem ay, card_erase_of_mem ax]
        have := card_pos.mpr ⟨a, ax⟩
        omega
      exact ay (eq.2.mp ⟨ax, eq.1.symm ▸ lt⟩).1
    have e := h.chain ex ey eq.1 (by rw [card_erase_of_mem ax, card_erase_of_mem ay]; omega)
    rw [← insert_erase ax, ← insert_erase ay]
    exact insert_subset_insert a e
  have e : (x.erase a).card ≤ (y.erase a).card := by
    by_cases ay : a ∈ y
    · by_contra! lt
      exact ax (eq.2.mpr ⟨ay, by omega⟩).1
    · rwa [erase_eq_of_notMem ax, erase_eq_of_notMem ay]
  have sg := (h.chain ex ey eq.1 e).trans (erase_subset _ _)
  rwa [erase_eq_of_notMem ax] at sg

end Mettapedia.Combinatorics.WitnessRigidity.SymmetricChains
