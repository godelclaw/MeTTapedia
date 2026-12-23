import Mettapedia.Combinatorics.WitnessRigidity.ReversibleCoset
import Mathlib.Algebra.Group.Action.Pointwise.Finset
import Mathlib.Logic.Equiv.Fintype
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Perm

/-!
# Moving subsets under all permutations

Every subset of the same size is reachable. The orbit of any
nonempty proper subset has at least as many elements as the base.
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.Reversible.Selection

open scoped Pointwise
open Equiv Finset MulAction

variable {I : Type*} [DecidableEq I] {s t : Finset I}

def member (s : Finset I) (i : I) := i ∈ s

theorem size (g : Perm I) (s : Finset I) : (g • s).card = s.card := by
  rw [smul_finset_def]
  exact card_image_of_injective _ g.injective

theorem move (eq : s.card = t.card) : ∃ g : Perm I, g • s = t := by
  have count : Fintype.card ↥s = Fintype.card ↥t := by simpa
  let e := Fintype.equivOfCardEq count
  refine ⟨e.extendSubtype,eq_of_subset_of_card_le ?_ (by rw [size,eq])⟩
  intro i hi
  obtain ⟨j,hj,rfl⟩ := mem_smul_finset.mp hi
  exact e.extendSubtype_mem j hj

theorem image_mem (g : Perm I) (s : Finset I) (i : I) :
    g i ∈ g • s ↔ i ∈ s := by
  refine ⟨fun h => ?_,fun hi => smul_mem_smul_finset hi⟩
  obtain ⟨j,hj,e⟩ := mem_smul_finset.mp h
  exact g.injective e ▸ hj

theorem choose_lower {n k : ℕ} (pos : 0 < k) (lt : k < n) :
    n ≤ n.choose k := by
  induction n generalizing k with
  | zero => omega
  | succ n ih =>
    cases k with
    | zero => omega
    | succ k =>
      by_cases last : k+1 = n
      · rw [last,Nat.choose_succ_self_right]
      rw [Nat.choose_succ_succ]
      have := ih (k := k.succ) pos (by omega)
      have := Nat.choose_pos (n := n) (k := k) (by omega)
      omega

variable [Fintype I]

theorem orbit_eq (s : Finset I) :
    orbit (Perm I) s = ↑(univ.powersetCard s.card : Finset (Finset I)) := by
  ext t
  rw [mem_coe,mem_powersetCard]
  refine ⟨?_,fun h => move h.2.symm⟩
  rintro ⟨g,rfl⟩
  exact ⟨subset_univ _,size g s⟩

theorem orbit_size (s : Finset I) :
    Nat.card (orbit (Perm I) s) = (Fintype.card I).choose s.card := by
  rw [orbit_eq]
  simp [Nat.card_eq_fintype_card]

theorem orbit_lower (ne : s.Nonempty) (lt : s.card < Fintype.card I) :
    Fintype.card I ≤ (stabilizer (Perm I) s).index := by
  rw [Subgroup.index_eq_card,← Nat.card_congr (orbitEquivQuotientStabilizer (Perm I) s),orbit_size]
  exact choose_lower (card_pos.mpr ne) lt

end Mettapedia.Combinatorics.WitnessRigidity.Reversible.Selection
