import Mettapedia.Combinatorics.WitnessRigidity.LabelAvoidExp

/-!
# Finite bounds on the exact worst loss in terms of label counts
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.LabelCover
open Finset CrossRead
open scoped Classical

noncomputable section

open Equiv

variable {Y L : Type*} [Fintype Y] {g : Y → L} {S T : Finset Y}

variable [Fintype L] {c : ℝ}

def intensity (L : Type*) [Fintype L] (r : ℕ) (c : ℝ) :=
  Fintype.card L * Real.exp (-(r:ℝ)*c)

theorem low_count (hc : 0 ≤ c)
    (h : ∀ a, (sizeOfClass g a : ℝ) * (1+c) ≤ c * (Fintype.card Y - S.card : ℝ)) :
    intensity L S.card c * Fintype.card (Perm Y) ≤ (omissions g S : ℝ) := by
  have hh (a : L) := avoid_lower (A := classOf g a) (S := S) hc (h a)
  unfold omissions intensity
  rw [Nat.cast_sum]
  exact le_trans (le_of_eq (by simp [mul_assoc])) (sum_le_sum (s := univ) (fun a _ => hh a))

theorem high_count (hc : 0 ≤ c)
    (h : ∀ a, c * Fintype.card Y ≤ (sizeOfClass g a:ℝ)) (S : Finset Y) :
    (omissions g S : ℝ) ≤ intensity L S.card c * Fintype.card (Perm Y) := by
  have hh (a : L) := avoid_upper (A := classOf g a) hc (h a) S
  unfold omissions intensity
  rw [Nat.cast_sum]
  exact (sum_le_sum (s := univ) (fun a _ => hh a)).trans_eq (by simp [mul_assoc])

theorem relative_low {z : ℝ} (hz : 0 ≤ z)
    (h : z * Fintype.card (Perm Y) ≤ (omissions g S : ℝ)) :
    z / (1 + z) * Fintype.card (Perm Y) ≤ (misses g S : ℝ) := by
  have hh : (omissions g S:ℝ) * Fintype.card (Perm Y) ≤
      (misses g S:ℝ) * (omissions g S + (Fintype.card (Perm Y):ℝ)) := by
    exact_mod_cast miss_lower g S
  have hm : (misses g S:ℝ) ≤ Fintype.card (Perm Y) := by
    exact_mod_cast (Nat.sub_le (Fintype.card (Perm Y)) (counts g S))
  have hp : (0:ℝ) < Fintype.card (Perm Y) := Nat.cast_pos.mpr Fintype.card_pos
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  apply le_of_mul_le_mul_right _ hp
  linarith [mul_le_mul_of_nonneg_right h (sub_nonneg.mpr hm)]

theorem value_low (hc : 0 ≤ c) (hs : T.card = S.card + 1)
    (h : ∀ a, (sizeOfClass g a : ℝ) * (1+c) ≤ c * (Fintype.card Y - S.card : ℝ)) :
    (T.card : ℝ) * (intensity L S.card c / (1 + intensity L S.card c)) ≤ risk g T := by
  rw [risk,risk_size hs,Nat.cast_mul,le_div_iff₀ (Nat.cast_pos.mpr Fintype.card_pos),mul_assoc]
  exact mul_le_mul_of_nonneg_left (relative_low (by unfold intensity;positivity)
    (low_count hc h)) (by positivity)

theorem value_high (hc : 0 ≤ c) (hs : T.card = S.card + 1)
    (h : ∀ a, c * Fintype.card Y ≤ (sizeOfClass g a:ℝ)) :
    risk g T ≤ (T.card : ℝ) * intensity L S.card c := by
  rw [risk,risk_size hs,Nat.cast_mul,div_le_iff₀ (Nat.cast_pos.mpr Fintype.card_pos),mul_assoc]
  exact mul_le_mul_of_nonneg_left ((Nat.cast_le.mpr (miss_upper g S)).trans
    (high_count hc h S)) (by positivity)

end

end Mettapedia.Combinatorics.WitnessRigidity.LabelCover
