import Mettapedia.Combinatorics.WitnessRigidity.PrefixTests
import Mettapedia.Combinatorics.WitnessRigidity.LabelLookup
import Mettapedia.Combinatorics.WitnessRigidity.LabelSuccinct

/-!
# Prefix tests for a palette value on four affine pieces
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.PrefixFormula
open Finset CrossRead LabelCover
open scoped Classical

noncomputable section

variable {Y L : Type*} [Fintype Y] {k t : ℕ}

open Form

def pieceSize (t k : ℕ) := 2 * (3 * 4^k) + label_size (t+1) k + 2

def fourSize (t k : ℕ) := 1 + 4 * (pieceSize t k + 1)

theorem split_test (hk : Fintype.card Y ≤ 2^k) (w : Seed Y (Fin 2)) (a : Fin 2) :
    Test (3*4^k) (fun y => label w y = a) := by
  obtain ⟨f,hf,ef⟩ := linear_bit k hk w.2
  obtain ⟨b,hb,eb⟩ := digit_test (n := 3*4^k) f (by omega) (a - w.1)
  refine ⟨b,hb,fun y => ?_⟩
  simp only [eb,ef]
  rw [eq_sub_iff_add_eq,add_comm]
  rfl

theorem piece_test (hk : Fintype.card Y ≤ 2^k) (w : FourSeed Y (Letter (t+1)))
    (a : Letter (t+1)) (z : Fin 2 × Fin 2) :
    Test (pieceSize t k) (fun y => cross label w.1 y = z ∧ label (w.2 z) y = a) := by
  obtain ⟨f,hf,ef⟩ := split_test hk w.1.1 z.1
  obtain ⟨g,hg,eg⟩ := split_test hk w.1.2 z.2
  obtain ⟨b,hb,eb⟩ := label_test hk (w.2 z) a
  rw [Fintype.card_fin] at hb
  refine ⟨meet (meet f g) b,?_,?_⟩
  · rw [pieceSize,size,size];omega
  · cases z; simp [eval,cross,ef,eg,eb]

theorem four_test (hk : Fintype.card Y ≤ 2^k) (w : FourSeed Y (Letter (t+1)))
    (a : Letter (t+1)) :
    Test (fourSize t k) (fun y => four w y = a) := by
  obtain ⟨f,hf,ef⟩ := any_test (P := fun z y => cross label w.1 y = z ∧
    label (w.2 z) y = a) univ (fun z _ => piece_test hk w a z)
  rw [card_univ,show Fintype.card (Fin 2 × Fin 2) = 4 by decide] at hf
  exact ⟨f,hf,by simpa [four,splitLabel] using ef⟩

end

end Mettapedia.Combinatorics.WitnessRigidity.PrefixFormula
