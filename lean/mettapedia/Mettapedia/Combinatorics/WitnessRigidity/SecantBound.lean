import Mettapedia.Combinatorics.WitnessRigidity.SecantSum

/-!
# All three residues of the polynomial degree
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.Secant
open Finset
open scoped Classical
open Jet Mass Tensor Minor

variable {n : ℕ}

variable {Y : Type*}

theorem between (f : Point n → Y) {h : ℕ} (a : 1 ≤ h)
    (lo : h * 3^n ≤ collisions f) (hi : collisions f ≤ (h+1) * 3^n) :
    Returns (share f) (line f h) := by
  intro s b q
  have t : (h:ℚ) * 3^n ≤ collisions f := by exact_mod_cast lo
  have v : (collisions f:ℚ) ≤ (h+1:ℚ) * 3^n := by exact_mod_cast hi
  have p : 0 < (h:ℚ)*(h+1:ℚ) := by positivity
  have r : 0 ≤ line f h := by
    apply nonneg_of_mul_nonneg_right _ p
    rw [line_eq _ a]
    linarith [show 0 ≤ (h:ℚ)*3^n by positivity]
  obtain ⟨j,u,e,rfl⟩ : ∃ j u : ℕ, u < 3 ∧ s = 3*j+u :=
    ⟨s / 3,s % 3,Nat.mod_lt _ (by decide), (Nat.div_add_mod _ _).symm⟩
  rw [rate_add,mul_comm (rate (3*j)),← mul_assoc]
  refine (mul_le_mul_of_nonneg_left (discount j) (mul_nonneg r (rate_pos _).le)).trans ?_
  have d : 1 ≤ (h:ℚ) := by exact_mod_cast a
  have g : (4:ℚ)/3 ≤ h+1 := by linarith
  rcases (show u = 0 ∨ u = 1 ∨ u = 2 by omega) with rfl|rfl|rfl
  · apply le_of_mul_le_mul_left _ p
    rw [← mul_assoc,← mul_assoc,line_eq _ a]
    refine le_trans ?_ (plane f a (by linarith) g le_rfl b q j)
    norm_num [rate]
  · rcases (show h = 1 ∨ 2 ≤ h by omega) with rfl|l
    · exact first_residue f b j q
    have m : (2:ℚ) ≤ h := by exact_mod_cast l
    apply le_of_mul_le_mul_left _ p
    rw [← mul_assoc,← mul_assoc,line_eq _ a]
    refine le_trans ?_ (plane f a le_rfl (by linarith) (by linarith) b q j)
    apply mul_le_mul_of_nonneg_right _ (pay_pos _).le
    norm_num [rate]
    linarith
  apply le_of_mul_le_mul_left _ p
  rw [← mul_assoc,← mul_assoc,line_eq _ a]
  refine le_trans ?_ (plane f a (by linarith) g le_rfl b q (j+1))
  rw [pay_add,mul_comm (pay j),← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (pay_pos _).le
  norm_num [rate,pay]
  linarith

end Mettapedia.Combinatorics.WitnessRigidity.Secant
