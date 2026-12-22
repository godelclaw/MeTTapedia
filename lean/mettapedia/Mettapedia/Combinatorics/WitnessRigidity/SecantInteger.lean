import Mettapedia.Combinatorics.WitnessRigidity.TriangularReduction

/-!
# Linear lower bounds through consecutive reciprocals
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.Secant
open Finset
open scoped Classical
open Jet Mass Tensor Minor

variable {n : ℕ}

theorem adjacent (h m : ℕ) :
    (2*(h:ℚ)+1-m)*m ≤ h*(h+1:ℚ) := by
  rcases le_or_gt m h with u|u
  · have v : (m:ℚ) ≤ h := by exact_mod_cast u
    nlinarith
  have v : (h:ℚ) + 1 ≤ m := by exact_mod_cast u
  nlinarith

theorem one_right {h m : ℕ} (a : 1 ≤ h) (p : 0 < m) {c : ℚ}
    (l : (h:ℚ) ≤ c) (u : 4/3 ≤ c) :
    (2*(h:ℚ)+1-m-c)*m ≤ h*(h+1:ℚ)/3 := by
  have b : 1 ≤ (m:ℚ) := by exact_mod_cast p
  rcases (show h = 1 ∨ h = 2 ∨ 3 ≤ h by omega) with rfl|rfl|e
  · rcases (show m = 1 ∨ 2 ≤ m by omega) with rfl|g
    · norm_num; linarith
    have d : 2 ≤ (m:ℚ) := by exact_mod_cast g
    norm_num
    nlinarith
  · norm_num at l ⊢
    have v := adjacent 1 m
    norm_num at v
    nlinarith
  have d : 3 ≤ (h:ℚ) := by exact_mod_cast e
  nlinarith [sq_nonneg ((h:ℚ)+1-2*m)]

theorem one_left {h : ℕ} (a : 1 ≤ h) (m : ℕ) :
    (3*(h:ℚ)+2-m)*m ≤ h*(h+1:ℚ)*3 := by
  rcases (show h = 1 ∨ 2 ≤ h by omega) with rfl|e
  · have v := adjacent 2 m
    norm_num at v ⊢
    linarith
  have d : 2 ≤ (h:ℚ) := by exact_mod_cast e
  nlinarith [sq_nonneg (3*(h:ℚ)+2-2*m)]

theorem far_left {h : ℕ} (a : 1 ≤ h) (v : ℕ) :
    (2*(h:ℚ)+1+(h+1:ℚ)*(v+2:ℚ))^2 ≤ 4*h*(h+1:ℚ)*3^(v+2) := by
  have d : 1 ≤ (h:ℚ) := by exact_mod_cast a
  induction v with
  | zero => norm_num; nlinarith
  | succ v ih =>
    let x := 2*(h:ℚ)+1+(h+1:ℚ)*(v+2:ℚ)
    have l : 2*((h:ℚ)+1) ≤ x := by unfold x; nlinarith
    change x^2 ≤ _ at ih
    rw [pow_succ _ (v+2),Nat.cast_succ,
      show 2*(h:ℚ)+1+(h+1:ℚ)*(v+1+2:ℚ) = x + (h+1:ℚ) by unfold x; ring]
    nlinarith

end Mettapedia.Combinatorics.WitnessRigidity.Secant
