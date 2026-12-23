import Mettapedia.Combinatorics.WitnessRigidity.InterleavingBinary
import Mathlib.Data.Fintype.Basic

/-!
# Three outcomes and a familiar sequence of lattice terms
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.Interleaving
open Set
open scoped Classical
namespace Three
open Tree
variable {a b c : Fin 3} {i j k : ℕ}
def next (x : Fin 3) : Fin 3 := if x = 0 then 1 else if x = 1 then 2 else 0
def prev (x : Fin 3) : Fin 3 := if x = 0 then 2 else if x = 1 then 0 else 1

theorem different : ∀ a : Fin 3, next a ≠ a ∧ prev a ≠ a ∧ next a ≠ prev a := by decide

theorem order : ∀ a b c : Fin 3, a ≠ b → a ≠ c → b ≠ c →
    (next c = a ∧ prev c = b) ∨ (next c = b ∧ prev c = a) := by decide

def level : ℕ → Fin 3 → Tree (Fin 3)
  | 0, c => .done c
  | i+1, c => either (.done c) (both (level i (next c)) (level i (prev c)))

theorem own {p : Fin 3 → Prop} (h : p c) (i : ℕ) : (level i c).guarantees p := by
  cases i
  · exact h
  exact either_win.mpr (.inl h)

theorem one (a b : Fin 3) (i : ℕ) :
    (level i a).guarantees (fun c => c = b) ↔ a = b := by
  induction i generalizing a with
  | zero => rfl
  | succ i ih =>
    rw [level,either_win,both_win,ih,ih]
    exact or_iff_left (fun h => (different a).2.2 (h.1.trans h.2.symm))

theorem two (a b : Fin 3) (i : ℕ) : (level (i+1) a).guarantees (fun c => c ≠ b) := by
  by_cases h : a = b
  · subst b
    exact either_win.mpr (.inr (both_win.mpr
      ⟨own (p := fun c => c ≠ a) (different a).1 i,own (p := fun c => c ≠ a) (different a).2.1 i⟩))
  exact own h _

theorem different_levels (h : a ≠ b) : ¬ level i a ≤ level j b := by
  intro he
  exact h ((one b a j).mp (accepts he ((one a a i).mpr rfl))).symm

end Three

end Mettapedia.Combinatorics.WitnessRigidity.Interleaving
