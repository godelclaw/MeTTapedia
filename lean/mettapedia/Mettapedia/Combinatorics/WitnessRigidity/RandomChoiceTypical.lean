import Mettapedia.Combinatorics.WitnessRigidity.RandomChoiceExponent
import Mettapedia.Combinatorics.WitnessRigidity.RandomChoiceWindow

/-!
# All separate scales and exponentially many small restrictions can miss the obstruction
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.RandomChoice
open Finset
open scoped Classical


theorem many (r : ℕ) (h : 5 ≤ r) :
    1 - ((3 * (↑(2*r : ℕ) : ℚ) + 1) / 2^(2*r) + (1/2 : ℚ)^(2^(2*r))) ≤
      prob (fun z : Square (2*r) => Gap z ∧ Tests (2^r) z) := by
  have ht : 10 ≤ 2*r := by omega
  have hp : 0 < 2*r := by omega
  let _ : NeZero (2*r * 2^(2*r)) := ⟨by positivity⟩
  let _ : NeZero (2*(2*r)) := ⟨by positivity⟩
  have hu := local_gap (A := Fin (2*r * 2^(2*r))) (B := Fin (2^(2*r)))
    (W := Fin (2*(2*r))) (2^r)
  simp only [Fintype.card_fin] at hu
  exact (sub_le_sub_left (add_le_add (price ht) (local_price r h)) _).trans hu

/-- A single probability statement, simultaneously over all choices of 32 request pairs. -/
theorem example32 :
    (31:ℚ)/32 ≤ prob (fun z : Square 10 => Gap z ∧ Tests 32 z) := by
  have h := many 5 le_rfl
  have hl := pow_le_pow_of_le_one (show (0:ℚ) ≤ 1/2 by norm_num) (by norm_num)
    (show 10 ≤ 2^(2*5) by decide)
  refine le_trans ?_ h
  exact (show (31:ℚ)/32 ≤ 1 - ((3 * (↑(2*5 : ℕ) : ℚ) + 1) / 2^(2*5) +
    (1/2 : ℚ)^10) by norm_num).trans (sub_le_sub_left (add_le_add le_rfl hl) _)

end Mettapedia.Combinatorics.WitnessRigidity.RandomChoice
