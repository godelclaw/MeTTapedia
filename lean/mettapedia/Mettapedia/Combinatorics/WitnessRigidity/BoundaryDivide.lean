import Mettapedia.Combinatorics.WitnessRigidity.BoundaryLoss

/-!
# Equality in the dimension recurrence
-/

open Finset Module
namespace Mettapedia.Combinatorics.WitnessRigidity
namespace BoundaryRank

open Filtration

variable {r s t a b : ℕ} {u v : ℚ}


theorem large_loss (r4 : 4 ≤ s+a) (a3 : 3 ≤ a)
    (low : tariff s ≤ u) (opp : 2*tariff a ≤ v) (eq : u+v = 2*tariff (s+a)) :
    u = tariff s ∧ (s = 0 ∨ s+a = 4 ∧ s = 1) := by
  have e : 2*tariff (s+a) ≤ tariff s + 2*tariff a := by
    unfold tariff
    linarith [price_big a3 r4]
  refine ⟨by linarith,?_⟩
  by_cases z : s = 0
  · exact .inl z
  have h := tariff_mono a3
  rw [tariff_small (by decide)] at h
  norm_num at h
  have st := tariff_lt (s+a)
  have so : s = 1 := by
    by_contra no
    have := tariff_mono (show 2 ≤ s by omega)
    rw [tariff_small (by decide)] at this
    norm_num at this
    linarith
  by_cases r : s+a = 4
  · exact .inr ⟨r,so⟩
  have h4 := tariff_mono (show 4 ≤ a by omega)
  rw [tariff,price_eq (by decide)] at h4
  rw [so,tariff_small (by decide)] at low
  norm_num at h4 low
  linarith

theorem small_loss (r4 : 4 ≤ s+a) (lo : 1 ≤ a) (hi : a ≤ 2)
    (low : tariff s ≤ u) (opp : 3+(a:ℚ) ≤ v) (eq : u+v = 2*tariff (s+a)) :
    u = tariff s ∧ (a = 1 ∨ s+a = 4 ∧ s = 2) := by
  have e : 2*tariff (s+a) ≤ tariff s + (3+a) := by
    unfold tariff
    linarith [price_little lo hi r4]
  refine ⟨by linarith,?_⟩
  by_cases z : a = 1
  · exact .inl z
  by_cases sm : s = 2
  · exact .inr ⟨by omega,sm⟩
  have h := tariff_mono (show 3 ≤ s by omega)
  rw [tariff_small (by decide)] at h
  rw [show a = 2 by omega] at opp
  norm_num at h opp
  linarith [tariff_lt (s+a)]

theorem divide (r4 : 4 ≤ r) (le : s ≤ t) (sa : s+a = r) (tb : t+b = r)
    (low : tariff s ≤ u) (other : tariff t ≤ v)
    (opl : 2*tariff b ≤ u) (opr : 2*tariff a ≤ v)
    (little : 3 ≤ t → 1 ≤ a → a ≤ 2 → 3+(a:ℚ) ≤ v)
    (eq : u+v = 2*tariff r) :
    u = tariff s ∧ ((s = r ∧ t = r ∧ v = tariff r) ∨ s = 0 ∨ s+1 = r ∨
       (r = 4 ∧ 1 ≤ s ∧ s ≤ 2)) := by
  by_cases z : a = 0
  · have s0 : s = r := by omega
    have t0 : t = r := by omega
    rw [s0] at low ⊢
    rw [t0] at other ⊢
    exact ⟨by linarith,.inl ⟨rfl,rfl,by linarith⟩⟩
  subst r
  by_cases big : 3 ≤ a
  · obtain ⟨u0,e⟩ := large_loss r4 big low opr eq
    exact ⟨u0,by right; omega⟩
  by_cases t3 : 3 ≤ t
  · obtain ⟨u0,e⟩ := small_loss r4 (by omega) (by omega) low
      (little t3 (by omega) (by omega)) eq
    exact ⟨u0,by right; omega⟩
  rw [show a = 2 by omega,tariff_small (by decide)] at opr
  rw [show b = 2 by omega,tariff_small (by decide)] at opl
  norm_num at opl opr
  linarith [tariff_lt (s+a)]

end BoundaryRank
end Mettapedia.Combinatorics.WitnessRigidity
