import Mettapedia.Combinatorics.WitnessRigidity.TwentyTriples

/-!
# At least two unwanted zeros

Any assignment of colors in the ternary field to the six positions
has two distinct triples of sum zero. One may normalize the last
color to zero, since translations preserve three-term sums. The
interpolation law therefore rules out a single quadratic equation.
-/

open Finset
namespace Mettapedia.Combinatorics.WitnessRigidity

namespace ConferenceSection



def colors (a b c d e : F) : ℕ → F
  | 0 => a
  | 1 => b
  | 2 => c
  | 3 => d
  | _ => e

theorem triple_congr {u v : ℕ → F} (h : ∀ i, i < 5 → u i = v i) (t : ℕ) :
    triple u t = triple v t := by
  simp only [triple,dot,h _ (by decide : 0 < 5),h _ (by decide : 1 < 5),
    h _ (by decide : 2 < 5),h _ (by decide : 3 < 5),h _ (by decide : 4 < 5)]

set_option maxHeartbeats 1000000 in
theorem two_triples (u : ℕ → F) :
    ∃ i j : Fin 20, i ≠ j ∧ triple u i.val = 0 ∧ triple u j.val = 0 := by
  have check : ∀ a b c d e : F, ∃ i j : Fin 20,
      i ≠ j ∧ triple (colors a b c d e) i.val = 0 ∧ triple (colors a b c d e) j.val = 0 := by
    decide +kernel
  obtain ⟨i,j,ne,h₁,h₂⟩ := check (u 0) (u 1) (u 2) (u 3) (u 4)
  have he (k) (hk : k < 5) : u k = colors (u 0) (u 1) (u 2) (u 3) (u 4) k := by
    have hh : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by omega
    rcases hh with rfl|rfl|rfl|rfl|rfl <;> rfl
  exact ⟨i,j,ne,(triple_congr he _).trans h₁,(triple_congr he _).trans h₂⟩

theorem Rule.two_zeros {g : ℕ → F} (h : Rule g) (zero : ∀ i, i < 12 → g (good i) = 0) :
    ∃ i j : Fin 20, i ≠ j ∧ g (bad i.val) = 0 ∧ g (bad j.val) = 0 := by
  obtain ⟨u,hu⟩ := h
  obtain ⟨i,j,ne,h₁,h₂⟩ := two_triples u
  exact ⟨i,j,ne,by rw [hu i,predict_zero _ zero,h₁,zero_add],
    by rw [hu j,predict_zero _ zero,h₂,zero_add]⟩

theorem AffineRule.zeros {g : ℕ → F} (h : AffineRule g) (zero : ∀ i, i < 12 → g (good i) = 0)
    (t : Fin 20) : g (bad t.val) = 0 :=
  (h t).trans (predict_zero _ zero _)

theorem feature_one : feature 5 = fun _ => 1 := by funext x; simp [feature]

theorem feature_rule (i : Fin 6) : Rule (feature i) := by
  have h : pair i 5 = feature i := by funext x; simp [pair,feature_one]
  rw [← h]
  exact pair_features i 5

end ConferenceSection

end Mettapedia.Combinatorics.WitnessRigidity
