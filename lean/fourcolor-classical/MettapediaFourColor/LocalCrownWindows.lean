import MettapediaFourColor.LocalCrownCycles

/-!
# Chords leaving intervals

Read backwards from the last vertex of a run. In each size window
[a,b], count only chords from the first a vertices to positions at
least b. These chords work for every length in the window. Only
intervals of length at most half the base order are needed.
-/
namespace FourColor.Augment.Local.Crown
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192

def offset (j : Fin 3) (o : X) : Equiv.Perm X := (Equiv.subLeft o).trans (order j)

def escapes (j : Fin 3) (o : X) (a b : ℕ) :=
  (Finset.range a).filter fun (r : ℕ) =>
    b ≤ ((offset j o).symm (chord j (offset j o (Fin.ofNat 38 r)))).val

set_option maxHeartbeats 1500000 in
-- Three cyclic orders, 38 choices of last vertex and seven windows.
theorem windows : ∀ j o,
    3 ≤ (escapes j o 3 4).card ∧ 3 ≤ (escapes j o 5 5).card ∧
    4 ≤ (escapes j o 6 7).card ∧ 4 ≤ (escapes j o 8 9).card ∧
    4 ≤ (escapes j o 10 12).card ∧ 4 ≤ (escapes j o 13 16).card ∧
    4 ≤ (escapes j o 17 19).card := by decide +kernel

end FourColor.Augment.Local.Crown
