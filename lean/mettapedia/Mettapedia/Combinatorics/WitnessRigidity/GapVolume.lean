import Mettapedia.Combinatorics.WitnessRigidity.CrossReadAccounting

/-!
# Counting small sets of reversed orientations
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.RereadGap
open Finset CrossRead CrossMass
open scoped Classical

noncomputable section

variable {J : Type*} [Fintype J] {D m g : ℕ}

def ball (J : Type*) [Fintype J] (r : ℕ) :=
  (univ : Finset J).powerset.filter (fun S => S.card ≤ r)

@[simp] theorem mem_ball {S : Finset J} {r : ℕ} : S ∈ ball J r ↔ S.card ≤ r := by
  simp [ball]

theorem volume_weight {q : ℝ} (hq : 0 < q) (hl : q ≤ 1) (r : ℕ) :
    (ball J r).card * q^r ≤ (1+q)^Fintype.card J := by
  have he := prod_one_add (f := fun _ : J => q) univ
  simp only [prod_const,card_univ] at he
  rw [he,← nsmul_eq_mul,← sum_const]
  refine le_trans (sum_le_sum (s := ball J r) (g := fun S => q^S.card)
    fun _ h => pow_le_pow_of_le_one hq.le hl (mem_ball.mp h)) ?_
  exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => by positivity

theorem volume_step (hd : 0 < D) :
    (1+((4:ℝ)*D)⁻¹)^(2*D) ≤ 2 := by
  let r : ℝ := ((4:ℝ)*D)⁻¹
  have hd' : (1:ℝ) ≤ D := by exact_mod_cast hd
  have hr : r ≤ 1 := by unfold r; exact inv_le_one_of_one_le₀ (by linarith)
  have he : (1:ℝ)/2 ≤ (1-r)^(2*D) := by
    rw [sub_eq_add_neg]
    apply le_trans _ (one_add_mul_le_pow (by linarith : (-2:ℝ) ≤ -r) _)
    push_cast
    unfold r
    field_simp
    linarith
  apply le_of_mul_le_mul_left _ (by norm_num : (0:ℝ) < 1/2)
  change 1/2 * (1+r)^(2*D) ≤ _
  refine (mul_le_mul_of_nonneg_right he (by unfold r; positivity)).trans ?_
  rw [← mul_pow]
  simpa using pow_le_one₀ (mul_nonneg (sub_nonneg.mpr hr) (by unfold r; positivity))
    (show (1-r)*(1+r) ≤ 1 by linarith only [sq_nonneg r]) (n := 2*D)

theorem volume (hd : 0 < D) (hn : Fintype.card J ≤ 2*D*m) (hg : 8*D*g ≤ m) :
    ((ball J (2*g)).card : ℝ) ≤ 2^(2*m) := by
  have hd' : (1:ℝ) ≤ D := by exact_mod_cast hd
  have hr : ((4:ℝ)*D)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  have hu := volume_weight (J := J) (by positivity) hr (2*g)
  rw [inv_pow,← div_eq_mul_inv,div_le_iff₀ (by positivity)] at hu
  rw [two_mul m,pow_add]
  refine hu.trans (mul_le_mul ?_ ?_ (by positivity) (by positivity))
  · refine (pow_le_pow_right₀ (by simp) hn).trans ?_
    rw [pow_mul]
    exact pow_le_pow_left₀ (by positivity) (volume_step hd) _
  · have hh : (4:ℝ)*D ≤ 2^(4*D) := by exact_mod_cast (Nat.lt_two_pow_self (n := 4*D)).le
    refine (pow_le_pow_left₀ (by positivity) hh (2*g)).trans ?_
    rw [← pow_mul,show 4*D*(2*g) = 8*D*g by ring]
    exact pow_le_pow_right₀ (by norm_num) hg

end

end Mettapedia.Combinatorics.WitnessRigidity.RereadGap
