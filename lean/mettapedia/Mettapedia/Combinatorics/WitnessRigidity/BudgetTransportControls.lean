import Mettapedia.Combinatorics.WitnessRigidity.BudgetTransportHistory
import Mettapedia.Combinatorics.WitnessRigidity.BudgetTransportAdaptive

/-!
# Controls for changing histories and reading witnesses
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.Priced
open Finset Disclosure
open scoped Classical

/-- Each observation omits one of three rows. -/
def pairs (i : Fin 3) : Finset (Fin 3) := univ.erase i

theorem pairs_distinguish (x y : Fin 3)
    (h : answer pairs {x} = answer pairs {y}) : x = y := by
  by_contra ne
  have yes : answer pairs {y} x = true :=
    answer_iff.mpr ⟨y, mem_singleton_self _, mem_erase.mpr ⟨Ne.symm ne, mem_univ _⟩⟩
  rw [← h] at yes
  obtain ⟨w, hw, e⟩ := answer_iff.mp yes
  exact (mem_erase.mp e).1 (mem_singleton.mp hw)

/-- Two queries decide whether the unknown menu is nonempty. Even the
complete report cannot select a member for every nonempty menu. -/
theorem pairs_gap :
    (∃ p, Decides pairs univ univ p ∧ ∀ s ⊆ univ, (p.run (answer pairs s)).1.length ≤ 2) ∧
    ¬ ∃ f, Extracts pairs univ univ f := by
  have sub : ∀ i, pairs i ⊆ univ := fun _ => subset_univ _
  constructor
  · rw [decision_iff sub (Subset.refl _) (fun l => l.length ≤ 2)]
    refine ⟨[0,1], ?_, le_rfl⟩
    intro w _
    by_cases hw : w = 0
    · exact ⟨1, by simp, mem_erase.mpr ⟨by simp [hw], mem_univ _⟩, sub _⟩
    · exact ⟨0, by simp, mem_erase.mpr ⟨hw, mem_univ _⟩, sub _⟩
  · rw [extraction_iff sub (Subset.refl _), core_empty_iff]
    intro h
    have stop : Stopping (Inside pairs univ) univ := by
      rw [stopping_iff]
      unfold Inside pairs
      decide
    exact univ_nonempty.ne_empty (h _ (Subset.refl _) stop)

def before (w : Bool) (_ : Unit) : ℕ := if w then 1 else 0
def after (w : Bool) (_ : Unit) : ℕ := if w then 1 else 2
def accept (_ : Bool) (_ : Unit) := True

/-- Adding a nonnegative surcharge to just one history reverses the order.
The kept witness is usable at the former price but misses the new threshold. -/
theorem surcharge :
    (∀ w x, before w x ≤ after w x) ∧
    Covers accept before univ {false} ∧ ¬ Covers accept after univ {false} := by
  refine ⟨fun w _ => by cases w <;> simp [before, after], ?_, ?_⟩
  · exact fun _ _ _ _ => ⟨false, mem_singleton_self _, trivial, Nat.zero_le _⟩
  · intro h
    obtain ⟨v, hv, _, le⟩ := h true (mem_univ _) () trivial
    simp [after, mem_singleton.mp hv] at le

/-- The extra charge causes no conflict if the two histories never coexist. -/
theorem surcharge_restricted (t : Finset Bool) (bound : t.card ≤ 1) :
    Safe accept before accept after t := by
  rw [safe_iff]
  intro w hw _ _
  refine ⟨(), trivial, fun v hv _ _ => ⟨trivial, ?_⟩⟩
  rw [card_le_one.mp bound v hv w hw]

/-- A transition may erase a previously satisfactory replacement. -/
def keepTrue (w : Bool) : Finset Bool := if w then {w} else ∅

theorem blocked_successor :
    ¬ Valid accept before keepTrue accept before univ := by
  intro h
  have e := h _ (Subset.refl _) _ (subset_univ _) surcharge.2.1
  have ht : true ∈ extendMenu keepTrue univ :=
    mem_extendMenu.mpr ⟨true, mem_univ _, by simp [keepTrue]⟩
  obtain ⟨v, hv, _⟩ := e true ht () trivial
  simp [mem_extendMenu, keepTrue] at hv

/-- A finite universe is essential for a single uniform decomposition.
Each tail test also accepts zero. Every finite menu permits an old cutoff
isolating zero, although no fixed cutoff isolates it on every menu. -/
def tailTest (w x : ℕ) := w = 0 ∨ x ≤ w

theorem local_tail (t : Finset ℕ) :
    Safe tailTest (fun _ _ => (0 : ℕ)) (fun w (_ : Unit) => w = 0) (fun _ _ => (0 : ℕ)) t := by
  rw [safe_iff]
  intro w _ _ e
  refine ⟨t.sup id + 1, .inl e, fun v hv h _ => ⟨?_, le_rfl⟩⟩
  exact h.resolve_right (Nat.not_succ_le_self _ ∘ fun h => h.trans (le_sup (f := id) hv))

theorem no_uniform_tail : ¬ ∃ x, ∀ v, tailTest v x → v = 0 := by
  rintro ⟨x, h⟩
  exact Nat.succ_ne_zero x (h (x+1) (.inr (Nat.le_succ x)))

end Mettapedia.Combinatorics.WitnessRigidity.Priced
