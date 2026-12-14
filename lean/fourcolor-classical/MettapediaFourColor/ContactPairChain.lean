import MettapediaFourColor.ContactPairLaw
import MettapediaFourColor.FiveRingPairing

/-!
# The oriented contact condition disappears after two copies

The join identifies only the two boundary vertices in their given order.
Every step retains a complete colouring of the sixteen-vertex graph.
This is an interface theorem for compositions. It does not assert such
chains occur inside arbitrary triangulations.
-/
namespace FourColor.SixteenContact
open FiveRingReturn (pair)

/-- Glue the second ordered edge to the first edge of the next copy. -/
def Chain : ℕ → C → C → C → C → Prop
  | 0, a, b, c, d => a = c ∧ b = d
  | n+1, a, b, c, d => ∃ z : graph.Coloring C,
    z 1 = a ∧ z 5 = b ∧ Chain n (z 10) (z 14) c d

variable {a b c d : C}

theorem one_copy (ab : a ≠ b) (cd : c ≠ d) :
    Chain 1 a b c d ↔ pair a b = pair c d ∧ (a ≠ c ∨ b ≠ d) := by
  have shape : ∀ i j k l : C, i ≠ j → k ≠ l →
      (Allowed i j k l ↔ pair i j = pair k l ∧ (i ≠ k ∨ j ≠ l)) := by
    unfold Allowed
    decide +kernel
  exact (exact_relation ab cd).trans (shape _ _ _ _ ab cd)

private theorem spare : ∀ a b c d : C, a ≠ b → c ≠ d → pair a b = pair c d →
    ∃ i j : C, i ≠ j ∧ (pair a b = pair i j ∧ (a ≠ i ∨ b ≠ j)) ∧
      (pair i j = pair c d ∧ (i ≠ c ∨ j ≠ d)) := by decide +kernel

theorem chain_iff (n : ℕ) (ab : a ≠ b) (cd : c ≠ d) :
    Chain (n+2) a b c d ↔ pair a b = pair c d := by
  induction n generalizing a b with
  | zero =>
    constructor
    · rintro ⟨z,rfl,rfl,tail⟩
      have middle : z 10 ≠ z 14 := z.valid (by decide)
      have head : Chain 1 (z 1) (z 5) (z 10) (z 14) := ⟨z,rfl,rfl,rfl,rfl⟩
      exact ((one_copy ab middle).mp head).1.trans ((one_copy middle cd).mp tail).1
    · intro same
      obtain ⟨i,j,mid,first,last⟩ := spare a b c d ab cd same
      obtain ⟨z,left,right,rfl,rfl⟩ := (one_copy ab mid).mpr first
      exact ⟨z,left,right,(one_copy mid cd).mpr last⟩
  | succ n ih =>
    constructor
    · rintro ⟨z,rfl,rfl,tail⟩
      have middle : z 10 ≠ z 14 := z.valid (by decide)
      have head : Chain 1 (z 1) (z 5) (z 10) (z 14) := ⟨z,rfl,rfl,rfl,rfl⟩
      exact ((one_copy ab middle).mp head).1.trans ((ih middle).mp tail)
    · intro same
      obtain ⟨i,j,mid,first,last⟩ := spare a b c d ab cd same
      obtain ⟨z,left,right,rfl,rfl⟩ := (one_copy ab mid).mpr first
      exact ⟨z,left,right,(ih mid).mpr last.1⟩

end FourColor.SixteenContact
