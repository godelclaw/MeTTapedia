import Mettapedia.Combinatorics.WitnessRigidity.ArrayCoalitionTranslate

/-!
# Every pair and both adjacent competitors in the cyclic examples
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.ArrayCoalition
open Finset
open scoped Classical

noncomputable section

open TwoFamilies
variable {V : Panel} {i j x y : Point} {b : Bool} {T : Test}


theorem shifted_count (b : Bool) (i j : Point) :
    (together (cyclic b) i j).card = pattern (j-i) := by
  have he : together (cyclic b) i j =
      ((cyclic b).filter fun T => i ∈ T).filter fun T => j ∈ T := by
    ext T
    simp [together,and_assoc]
  rw [he,focus,filter_image]
  simp only [in_shift]
  rw [card_image_of_injective _ (shift_inj _),centered_counts]

theorem shifted_reach (b : Bool) (i : Point) :
    (reach (cyclic b) i (i+1) (i+ -1)).card = if b then 4 else 3 := by
  have he : reach (cyclic b) i (i+1) (i+ -1) =
      ((cyclic b).filter fun T => i ∈ T).filter fun T => i+1 ∈ T ∨ i+ -1 ∈ T := by
    ext T
    simp [reach,and_assoc]
  rw [he,focus,filter_image]
  simp only [in_shift,add_sub_cancel_left]
  rw [card_image_of_injective _ (shift_inj _),centered_reach]

theorem all_pairs (b : Bool) : CoverTwo (cyclic b) := by
  intro i j _
  have hp : 0 < (together (cyclic b) i j).card := by
    rw [shifted_count,pattern]
    split_ifs <;> decide
  obtain ⟨T,ht⟩ := card_pos.mp hp
  exact ⟨_,mem_filter.mp ht⟩

theorem size (b : Bool) : (cyclic b).card = 105 := by
  have hf : (prototype b).card = 3 := by cases b <;> decide +kernel
  have hl := schoenheim (all_pairs b) (by decide : 2 ≤ 4) (fun T ht => (uniform b T ht).le)
  rw [Fintype.card_fin] at hl
  have he : benchmark 35 4 = 105 := by decide
  rw [he] at hl
  refine le_antisymm ?_ hl
  refine card_biUnion_le.trans ?_
  simp only [card_image_of_injective _ (shift_inj _),hf,sum_const,card_univ,
    Fintype.card_fin,smul_eq_mul]
  decide

end

end Mettapedia.Combinatorics.WitnessRigidity.ArrayCoalition
