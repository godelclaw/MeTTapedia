import Mettapedia.Combinatorics.WitnessRigidity.PrivateSums

/-!
# Ternary check widths

Two private checked labels realize every residue. If one side has
these two labels the exact width is the number of shared assignments
times the number of private residues on the other side.
-/

open Finset
namespace Mettapedia.Combinatorics.WitnessRigidity

variable {J : Type*} [DecidableEq J] {M S T H B Z L R : Finset J} {a : F} {j : J} {r : ℕ}

def checks (H : Finset J) (j : J) : F := bit F j H

theorem checks_reachable (M H : Finset J) :
    reachable M (checks H) = (range ((M ∩ H).card+1)).image (fun n : ℕ => (n:F)) := by
  ext r
  rw [mem_reachable,mem_image]
  constructor
  · rintro ⟨z,hz,rfl⟩
    refine ⟨(H ∩ z).card,mem_range.mpr ?_,(bit_sum z H).symm⟩
    rw [inter_comm M]
    exact Nat.lt_succ_of_le (card_le_card (inter_subset_inter (Subset.refl _) hz))
  · rintro ⟨n,hn,rfl⟩
    obtain ⟨z,hz,he⟩ := exists_subset_card_eq (Nat.le_of_lt_succ (mem_range.mp hn))
    refine ⟨z,hz.trans inter_subset_left,?_⟩
    rw [show (∑ j ∈ z, checks H j) = ((H ∩ z).card:F) from bit_sum z H,
      inter_eq_right.mpr (hz.trans inter_subset_right),he]

theorem checks_full (h : 2 ≤ (M ∩ H).card) : reachable M (checks H) = univ := by
  rw [checks_reachable]
  apply eq_univ_iff_forall.mpr
  intro r
  rcases (show ∀ x : F, x = 0 ∨ x = 1 ∨ x = 2 by decide) r with rfl|rfl|rfl
  · exact mem_image.mpr ⟨0,mem_range.mpr (by omega),by decide⟩
  · exact mem_image.mpr ⟨1,mem_range.mpr (by omega),by decide⟩
  · exact mem_image.mpr ⟨2,mem_range.mpr (by omega),by decide⟩

theorem checks_card (M H : Finset J) :
    (reachable M (checks H)).card = min 3 ((M ∩ H).card+1) := by
  by_cases h : 2 ≤ (M ∩ H).card
  · rw [checks_full h,card_univ,min_eq_left (by omega)]
    exact ZMod.card 3
  · rw [checks_reachable]
    rcases (show (M ∩ H).card = 0 ∨ (M ∩ H).card = 1 by omega) with e|e <;> rw [e] <;> decide

def ternaryWidth (M H T S : Finset J) (a : F) := width M T S (checks H) a

theorem ternaryWidth.swap (h : M ⊆ T ∪ S) (H : Finset J) (a : F) :
    ternaryWidth M H T S a = ternaryWidth M H S T a := width_swap h _ _

theorem ternaryWidth.upper (M H T S : Finset J) (a : F) :
    ternaryWidth M H T S a ≤
      2^(M ∩ (T ∩ S)).card * min 3 ((((M ∩ T) \ S) ∩ H).card+1) := by
  rw [ternaryWidth,← checks_card]
  exact width_upper _ _ _ _ _

theorem ternaryWidth.full_right (h : 2 ≤ ((M \ T) ∩ H).card) (S : Finset J) (a : F) :
    ternaryWidth M H T S a =
      2^(M ∩ (T ∩ S)).card * min 3 ((((M ∩ T) \ S) ∩ H).card+1) := by
  rw [ternaryWidth,← checks_card]
  exact width_full_right (checks_full h) _ _

end Mettapedia.Combinatorics.WitnessRigidity
