import Mettapedia.Combinatorics.WitnessRigidity.MassSlope

/-!
# An interval criterion for fixed weights in arbitrary dimension
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.Mass
open Finset
open scoped Classical
open Jet

variable {k : ℕ} {μ : Point k → ℚ} {m : ℚ}

theorem Returns.weaken {a b : ℚ} (h : Returns μ a) (l : b ≤ a) : Returns μ b :=
  fun s v e => (mul_le_mul_of_nonneg_right l (rate_pos _).le).trans (h s v e)

theorem balanced (z : 0 ≤ m) (l : ∀ i, m ≤ 2 * μ i) (h : ∀ i, 2 * μ i ≤ 3 * m)
    (u : 3^k * m ≤ ∑ i, μ i) : Returns μ (3^k * m) := by
  intro s b q
  obtain ⟨j,r,lt,eq⟩ : ∃ j r : ℕ, r < 3 ∧ s = 3*j+r :=
    ⟨s / 3,s % 3,Nat.mod_lt _ (by decide), (Nat.div_add_mod _ _).symm⟩
  subst s
  rw [rate_add,mul_comm (rate (3*j)),← mul_assoc]
  have p : ∀ i, 0 ≤ μ i := fun i => by linarith [l i]
  refine (mul_le_mul_of_nonneg_left (discount j)
    (mul_nonneg (mul_nonneg (by positivity) z) (rate_pos _).le)).trans ?_
  by_cases a : r ≤ 1
  · have t := tangent_sum (c := μ) j r b q p z
      (fun i => by linarith [h i]) l (fun _ => le_rfl) (fun i => by linarith [h i])
    refine (mul_le_mul_of_nonneg_right ?_ (pay_pos j).le).trans t
    rcases (show r = 0 ∨ r = 1 by omega) with rfl|rfl <;>
      norm_num [rate] <;> linarith
  have a' : r = 2 := by omega
  subst r
  let c := fun i => μ i / 3 + m / 3
  have t := tangent_sum (c := c) j 2 b q p (show 0 ≤ m / 3 by positivity)
    (fun i => by linarith [h i]) (fun i => by linarith [l i])
    (fun i => by unfold c; linarith [l i]) (fun _ => le_rfl)
  refine (mul_le_mul_of_nonneg_right ?_ (pay_pos j).le).trans t
  unfold c
  simp_rw [div_eq_mul_inv]
  rw [sum_add_distrib,← sum_mul,sum_const,nsmul_eq_mul,card_univ,
    show Fintype.card (Point k) = 3^k by simp [Point],Nat.cast_pow,Nat.cast_ofNat]
  norm_num [rate]
  linarith

theorem uniform (k : ℕ) {m : ℚ} (h : 0 ≤ m) :
    Returns (fun _ : Point k => m) (3^k * m) := by
  apply balanced h (fun _ => by linarith) (fun _ => by linarith)
  simp [Point]

end Mettapedia.Combinatorics.WitnessRigidity.Mass
