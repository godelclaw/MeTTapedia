import Mettapedia.Combinatorics.WitnessRigidity.PathRepairSchedule
import Mettapedia.Combinatorics.WitnessRigidity.PathRepairCrossing

/-!
# Total progress and the minimum number of ticks
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.PathRepair
open Finset
open scoped Classical
variable {n b i : ℕ} {x y z : Clock}


def elapsed (n : ℕ) (x : Clock) := ∑ i ∈ range (n+1), x i

theorem increment (hi : i ≤ n) (ha : ∀ j ≤ n, j ≠ i → x j = y j) :
    elapsed n y - elapsed n x = y i - x i := by
  rw [elapsed,elapsed,← sum_sub_distrib]
  apply sum_eq_single_of_mem i (mem_range.mpr (by omega))
  intro j hj hji
  exact sub_eq_zero.mpr (ha j (Nat.le_of_lt_succ (mem_range.mp hj)) hji).symm

theorem Near.slow (h : Near n x y) : elapsed n y ≤ elapsed n x + 1 := by
  obtain ⟨i,hi,he,ha⟩ := h
  have hh := increment hi ha
  omega

theorem Tick.time (h : Tick n x y) : elapsed n y = elapsed n x + 1 := by
  obtain ⟨i,hi,he,ha⟩ := h
  have hh := increment hi ha
  omega

theorem total (n : ℕ) : elapsed n finish + 1 = 2^(n+1) := by
  induction n with
  | zero => simp [elapsed,finish]
  | succ n ih =>
    unfold elapsed at *
    rw [sum_range_succ _ (n+1),pow_succ _ (n+1)]
    change _ + (2:ℤ)^(n+1) + 1 = _
    omega

theorem earliest {h : ℕ} (p : ℕ → Clock) (hs : p 0 = 0)
    (he : ∀ i ≤ n, finish i ≤ p h i) (hm : ∀ i < h, Near n (p i) (p (i+1))) :
    2^(n+1) ≤ h+1 := by
  have hh (i : ℕ) (hi : i ≤ h) : elapsed n (p i) ≤ (i:ℤ) := by
    induction i with
    | zero => simp [hs,elapsed]
    | succ i ih =>
      have h₁ := ih (by omega)
      have h₂ := (hm i hi).slow
      omega
  have ht : elapsed n finish ≤ elapsed n (p h) :=
    sum_le_sum fun i hi => he i (Nat.le_of_lt_succ (mem_range.mp hi))
  have he' : (2:ℤ)^(n+1) ≤ (h:ℤ)+1 := by
    rw [← total]
    exact add_le_add_left (ht.trans (hh _ le_rfl)) _
  exact_mod_cast he'

end Mettapedia.Combinatorics.WitnessRigidity.PathRepair
