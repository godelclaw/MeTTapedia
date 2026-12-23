import Mettapedia.Combinatorics.WitnessRigidity.UniformTransportCrowd

/-!
# Exact worst penalty at every smaller support and at full size
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.UniformTransport
open Finset JointTest TreeTransport
open scoped Classical


namespace Cycle

variable {m n : ℕ}

theorem shift (hm : 0 < m) (h : m ≤ n) :
    (m : ℝ) * value (crowd h true) (crowd h false) price₂ ≤
      if m = n then 0 else 1 := by
  have hh := pair_list (side_injective h true) ((side_injective h false).comp
    (finRotate m).injective) hm price₂
  rw [relabel] at hh
  apply hh.trans
  by_cases he : m = n
  · subst n
    simp [price₂,miss,snd,side]
  rw [ite_eq_right he]
  cases m with
  | zero => omega
  | succ k =>
    rw [sum_eq_single (Fin.last k)]
    · exact (unit_miss snd snd _ _).2
    · rintro ⟨i,hi⟩ _ hne
      have hh' : i < k := by
        have hn : i ≠ k := fun he => hne (Fin.ext he)
        omega
      cases n with
      | zero => omega
      | succ l =>
        have hi' : i < l := by omega
        simp [price₂,miss,snd,side,finRotate_of_lt hh',Fin.castLE_mk,finRotate_of_lt hi']
    simp

theorem sharp (hm : 0 < m) (hn : 1 < n) (h : m ≤ n) :
    (m : ℝ) * (1 - penalty price₁ price₂ (crowd h true) (crowd h false)) =
      if m = n then 0 else 1 := by
  have h₁ := joint_lower hm hn h
  have h₂ := first_zero hm h
  have h₃ := shift hm h
  have hp := crowd_law hm h true
  have hq := crowd_law hm h false
  apply le_antisymm
  · rw [penalty,excess,h₂]
    linarith [mul_le_mul_of_nonneg_left h₁ (show (0:ℝ) ≤ m by positivity)]
  split
  · exact mul_nonneg (by positivity) (sub_nonneg.mpr (ceiling hp hq
      (unit_miss fst fst) (unit_miss snd snd)))
  exact smaller_upper hp hq (by rw [crowd_size,crowd_size]; exact min_le_left _ _) (by omega)

theorem maximal (hn : 1 < n) :
    penalty price₁ price₂ (crowd (le_refl n) true) (crowd (le_refl n) false) = 1 := by
  have hh := sharp (by omega) hn (le_refl n)
  have he : (0:ℝ) < n := by positivity
  rw [ite_eq_left rfl,mul_eq_zero] at hh
  exact (sub_eq_zero.mp (hh.resolve_left he.ne')).symm

end Cycle


end Mettapedia.Combinatorics.WitnessRigidity.UniformTransport
