import Mettapedia.Combinatorics.WitnessRigidity.TrioExamples

/-!
# Equal counts and equal multiplicities with a fourfold difference under products
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.Trio
open Finset
open scoped Classical
open Jet Mass Tensor Minor

variable {Y : Type*} {f : Point 2 → Y}

theorem price {y : Y} (p : #(cell f y) = 3)
    (e : ∀ x z, f x ≠ y → f x = f z → x = z) :
    #(univ.image f) = 7 ∧ (Flat f ↔ ∑ x ∈ cell f y, x = 0) := by
  refine ⟨seven p e,?_,fun a => ⟨y,p,a⟩⟩
  rintro ⟨z,r,u⟩
  have t : z = y := by
    obtain ⟨a,b,c,ab,_,_,w⟩ := card_eq_three.mp r
    have q : f a = z := in_cell.mp (by rw [w]; simp)
    have h : f b = z := in_cell.mp (by rw [w]; simp)
    by_contra v
    exact ab (e _ _ (q ▸ v) (q.trans h.symm))
  rwa [← t]

theorem first_line : #(univ.image (observe first)) = 7 ∧ Flat (observe first) := by
  have h : #(cell (observe first) 0) = 3 := by rw [test_first]; decide
  have i : ∀ a b c d : F, first a b ≠ 0 → first a b = first c d → a = c ∧ b = d := by decide
  have t := price h (fun x z l r => agree _ _ (i _ _ _ _ l r).1 (i _ _ _ _ l r).2)
  refine ⟨?_,t.2.mpr ?_⟩
  · convert t.1
  rw [test_first]
  decide

theorem second_triangle : #(univ.image (observe second)) = 7 ∧ ¬Flat (observe second) := by
  have h : #(cell (observe second) 0) = 3 := by rw [test_second]; decide
  have i : ∀ a b c d : F, second a b ≠ 0 → second a b = second c d → a = c ∧ b = d := by decide
  have t := price h (fun x z l r => agree _ _ (i _ _ _ _ l r).1 (i _ _ _ _ l r).2)
  refine ⟨?_,fun s => ?_⟩
  · convert t.1
  have r := t.2.mp s
  rw [test_second] at r
  exact (by decide : ∑ x ∈ ({row 0 0,row 0 1,row 1 0} : Finset (Point 2)), x ≠ 0) r

theorem control :
    ∃ a b : ℚ, Exact (copies (observe first) 39) a ∧
      Exact (copies (observe second) 39) b ∧ 4*a < b := by
  apply separation _ first_line.2 _ second_triangle.2
  · convert first_line.1
  · convert second_triangle.1

end Mettapedia.Combinatorics.WitnessRigidity.Trio
