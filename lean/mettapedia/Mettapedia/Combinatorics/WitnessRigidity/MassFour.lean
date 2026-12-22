import Mettapedia.Combinatorics.WitnessRigidity.MassPlan

/-!
# Four units on a plane with two short fibres and one split level

Four points each carry mass one half. The remaining five points
carry at least two units in total, between one quarter and one at
each point. Linear lower bounds suffice in all three degree classes.
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.Mass
open Finset
open scoped Classical
open Jet

variable {μ : Point 2 → ℚ}

theorem count_plane : #(univ : Finset (Point 2)) = 9 := by simp [Point]

theorem plane_sum (l : Point 2 → ℚ) (a b : ℚ) (S : Finset (Point 2)) (c : ℚ)
    (u : #S = 4) :
    ∑ i, (a * l i + b + if i ∈ S then c else 0) = a * (∑ i, l i) + 9*b + 4*c := by
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul,count_plane,
    ← sum_filter,show univ.filter (fun i => i ∈ S) = S by ext;simp,sum_const,nsmul_eq_mul,u]
  norm_num

theorem wide_group (S : Finset (Point 2)) (v : #S = 4)
    (l : ∀ i, 1/4 ≤ μ i) (h : ∀ i, μ i ≤ 1) (m : ∀ i ∈ S, μ i = 1/2)
    (a : 4 ≤ ∑ i, μ i) : Returns μ 4 := by
  intro s b q
  obtain ⟨j,r,lt,eq⟩ : ∃ j r : ℕ, r < 3 ∧ s = 3*j+r :=
    ⟨s / 3,s % 3,Nat.mod_lt _ (by decide), (Nat.div_add_mod _ _).symm⟩
  subst s
  rw [rate_add,mul_comm (rate (3*j)),← mul_assoc]
  have p : ∀ i, 0 ≤ μ i := fun i => by linarith [l i]
  by_cases z : r = 2
  · subst r
    let c := fun i => 11/27 * μ i + 4/27 + if i ∈ S then 1/27 else 0
    have d := tangent_sum (c := c) j 2 b q p (show (0:ℚ) ≤ 2/9 by norm_num)
      (fun i => by linarith [h i]) (fun i => by linarith [l i])
      (fun i => by unfold c; split_ifs with k <;> [linarith [m i k];linarith [l i]])
      (fun i => by unfold c; split_ifs with k <;> [linarith [m i k];linarith [h i]])
    refine (mul_le_mul_of_nonneg_left (discount j)
      (mul_nonneg (by norm_num) (rate_pos _).le)).trans ?_
    refine (mul_le_mul_of_nonneg_right ?_ (pay_pos j).le).trans d
    unfold c
    rw [plane_sum _ _ _ _ _ v]
    norm_num [rate]
    linarith
  let c := fun i => 5/9 * μ i + 1/9 + if i ∈ S then 1/9 else 0
  have d := tangent_sum (c := c) j r b q p (show (0:ℚ) ≤ 1/3 by norm_num)
    (fun i => by linarith [h i]) (fun i => by linarith [l i])
    (fun i => by unfold c; split_ifs with k <;> [linarith [m i k];linarith [l i]])
    (fun i => by unfold c; split_ifs with k <;> [linarith [m i k];linarith [h i]])
  unfold c at d
  rw [plane_sum _ _ _ _ _ v] at d
  rcases (show r = 0 ∨ r = 1 by omega) with rfl|rfl
  · cases j with
    | zero =>
      have t : ∑ i, b i = 0 := by omega
      have e : ∀ i, b i = 0 := fun i => Nat.eq_zero_of_le_zero
        ((single_le_sum (f := b) (fun _ _ => Nat.zero_le _) (mem_univ i)).trans t.le)
      simpa [e,rate,pay] using a
    | succ j =>
      have o := discount j
      rw [Nat.mul_succ,rate_add]
      apply le_trans _ d
      rw [pay_add]
      norm_num [rate,pay] at *
      linarith [show (0:ℚ) ≤ (1/3:ℚ)^j by positivity,
        mul_le_mul_of_nonneg_right a (show (0:ℚ) ≤ (1/3:ℚ)^j by positivity)]
  · refine (mul_le_mul_of_nonneg_left (discount j)
      (mul_nonneg (by norm_num) (rate_pos _).le)).trans ?_
    refine (mul_le_mul_of_nonneg_right ?_ (pay_pos j).le).trans d
    norm_num [rate];linarith

end Mettapedia.Combinatorics.WitnessRigidity.Mass
