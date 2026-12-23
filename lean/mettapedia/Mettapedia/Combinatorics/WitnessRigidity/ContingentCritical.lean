import Mettapedia.Combinatorics.WitnessRigidity.ContingentComparison

/-!
# A single critical population tests an entire order of distinctions

When every proper subset can win, a failed comparison on any smaller
group of inputs can be witnessed by a relabelling of states. All states,
including every future state, can be labelled inside that group.
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.Contingent.System
open Finset
variable {X A O W C D I : Type*} {n : ℕ}

def Critical (M : System X A O W) (p : Set X) (n : ℕ) :=
  ¬ M.wins p n ∧ ∀ t : Set X, t ⊆ p → t ≠ p → M.wins t n

theorem label_onto {z : Finset X} {t : Finset I} (ne : t.Nonempty) (le : t.card ≤ z.card) :
    ∃ k : X → I, (∀ x, k x ∈ t) ∧ ∀ i ∈ t, ∃ x ∈ z, k x = i := by
  classical
  have : Nonempty ↥t := ne.to_subtype
  obtain ⟨f,sub⟩ := Function.Embedding.exists_of_card_le_finset (α := ↥t) (s := z)
    (by simpa using le)
  refine ⟨fun x => (Function.invFun f x).val,fun x => (Function.invFun f x).property,?_⟩
  intro i hi
  refine ⟨f ⟨i,hi⟩,sub ⟨_,rfl⟩,?_⟩
  exact congrArg Subtype.val (Function.leftInverse_invFun f.injective ⟨i,hi⟩)

variable {r : I → C → Prop} {s : I → D → Prop} {M : System X A O W} {z : Finset X}

/-- This direction requires no bound on the alphabet and no visibility
of the base verifier. -/
theorem Critical.forces (crit : M.Critical ↑z n) (ts : ∀ i, ∃ d, s i d)
    (test : ∀ k : X → I, M.observed k s ↑z n → M.observed k r ↑z n) :
    Refines r s z.card := by
  intro t ne le h
  obtain ⟨c,hc⟩ := h
  obtain ⟨k,inside,onto⟩ := label_onto ne le
  by_contra fail
  have yes : M.observed k s ↑z n := by
    intro d
    refine M.ignore_sensor k s ts (crit.2 _ (fun _ hx => hx.1) ?_)
    intro eq
    apply fail
    refine ⟨d,fun i hi => ?_⟩
    obtain ⟨x,hx,rfl⟩ := onto i hi
    have mem : x ∈ cell k s ↑z d := eq.symm ▸ (show x ∈ (↑z : Set X) from hx)
    exact mem.2
  have no := M.erase_sensor k r (fun x => hc _ (inside x)) (test k yes c)
  exact crit.1 (M.wins_down (t := cell k r ↑z c) (fun x hx => ⟨hx,hc _ (inside x)⟩) no)

end Mettapedia.Combinatorics.WitnessRigidity.Contingent.System
