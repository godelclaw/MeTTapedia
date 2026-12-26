import Mettapedia.Combinatorics.WitnessRigidity.PeelSpokes

/-!
# The 32 sections of the aligned Petersen truth table

Each goal checks all 2^22 assignments of the remaining low bits
for a fixed assignment of the five high bits. A single evaluation
shares the cardinality thresholds and all four rounds.
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.PeelTable.Spokes
open Petersen Finset

theorem checked (h : Fin 32) : scheme.check (sample h.val) (ones 22) targets = 0 := by
  fin_cases h <;> decide +kernel

theorem aligned_bound {s : Finset Idx} {k q : ℕ} (a : Aligned s)
    (target : (k,q) ∈ targets) (empty : Priced.peel edge k s = ∅) : s.card < q := by
  obtain ⟨h, i, hi, read⟩ := covers s a
  exact sound.bound read (ones_bit hi) (checked h) target empty

end Mettapedia.Combinatorics.WitnessRigidity.PeelTable.Spokes
