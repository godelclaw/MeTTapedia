import Mettapedia.Combinatorics.WitnessRigidity.RandomChoiceUniform
import Mettapedia.Combinatorics.WitnessRigidity.RandomChoiceScales

/-!
# Exact probabilities for one cell and one answer group
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.RandomChoice
open Finset
open scoped Classical
open HierarchicalChoice
variable {A B W : Type*}
variable [Fintype W] [DecidableEq W] [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]


theorem bit : prob (fun b : Bool => b = true) = 1/2 := by
  norm_num [prob,Fintype.sum_bool]

theorem hit : prob (fun z : Bool → Bool => ∀ b, z b = true) = 1/4 := by
  rw [power (fun b : Bool => b = true),bit]
  norm_num

theorem no_pair :
    prob (fun z : W → Bool → Bool => ¬ Good z) = (3/4 : ℚ)^Fintype.card W := by
  have hh (z : W → Bool → Bool) : (¬ Good z) ↔ ∀ w, ¬ (∀ b, z w b = true) := by
    simp [Good]
  simp only [hh]
  rw [power (fun y : Bool → Bool => ¬ (∀ b, y b = true)),compl,hit]
  norm_num

theorem pair :
    prob (Good (W := W)) = 1 - (3/4 : ℚ)^Fintype.card W := by
  have h := no_pair (W := W)
  rw [compl] at h
  linarith

theorem row_miss (b : Bool) :
    prob (fun z : W → Bool → Bool => ∀ w, z w b ≠ true) = (1/2 : ℚ)^Fintype.card W := by
  rw [power (fun y : Bool → Bool => y b ≠ true),one (fun c : Bool => c ≠ true)]
  have he : prob (fun c : Bool => c ≠ true) = 1/2 := by norm_num [prob,Fintype.sum_bool]
  rw [he]

theorem pair_miss (i : A) :
    prob (fun z : Table A B W => ∀ j, ¬ Good (z j i)) =
      ((3/4 : ℚ)^Fintype.card W)^Fintype.card B := by
  rw [power (fun z : A → W → Bool → Bool => ¬ Good (z i)),
    one (fun z : W → Bool → Bool => ¬ Good z),no_pair]

theorem one_group (j : B) :
    prob (fun z : Table A B W => ∀ i, Good (z j i)) =
      (1 - (3/4 : ℚ)^Fintype.card W)^Fintype.card A := by
  rw [one (fun z : A → W → Bool → Bool => ∀ i, Good (z i)),power Good,pair]

theorem uncovered (j : B) (i : A) (b : Bool) :
    prob (fun z : Table A B W => ∀ w, z j i w b ≠ true) = (1/2 : ℚ)^Fintype.card W := by
  rw [one (fun z : A → W → Bool → Bool => ∀ w, z i w b ≠ true),
    one (fun z : W → Bool → Bool => ∀ w, z w b ≠ true),row_miss]

end Mettapedia.Combinatorics.WitnessRigidity.RandomChoice
