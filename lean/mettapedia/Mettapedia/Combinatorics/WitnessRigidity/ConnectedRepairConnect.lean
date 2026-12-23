import Mettapedia.Combinatorics.WitnessRigidity.ConnectedRepairAnchor

/-!
# Joining arbitrary signed states at the sharp unit budget
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.ConnectedRepair
open Finset PathRepair
open scoped Classical
variable {n k b i r d L : ℕ} {x y z : Clock}
variable {a c e : ℤ}


theorem upward (n k : ℕ) : Path n (radius n+1) 0 (line k) := by
  induction k with
  | zero =>
    rw [Nat.cast_zero,show line 0 = 0 by ext i; simp [line]]
    exact wait ((clean _).1.trans_le (Nat.zero_le _))
  | succ k ih =>
    have hh := offset (k:ℤ) (from_schedule (schedule n))
    have he : line k + finish = line (k+1) := by
      ext i
      simp [line,finish,add_mul]
    rw [add_zero,he] at hh
    rw [Nat.cast_succ]
    exact ih.trans hh

theorem reach_line (n : ℕ) (a : ℤ) : Path n (radius n+1) 0 (line a) := by
  by_cases ha : 0 ≤ a
  · simpa only [Int.toNat_of_nonneg ha] using upward n a.toNat
  have hh : -line (-a) = line a := by ext i; simp [line]
  simpa only [Int.toNat_of_nonneg (show 0 ≤ -a by omega),hh] using
    from_zero (upward n (-a).toNat)

def allowance (n : ℕ) := max (radius n+1) (n-1)

theorem reachable (hn : 2 ≤ n) (hr : allowance n ≤ r) (hx : bill n x ≤ r) :
    Path n r 0 x := by
  obtain ⟨y,hxy,hf⟩ := reduce hx
  have hv : bill n y ≤ r := by
    cases hxy with
    | single h => exact h.2.1
    | tail _ h => exact h.2.1
  obtain ⟨z,hyz,hh,ha⟩ := focus hn hv hf
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le' hn
  have hw : room (z 0) (z 1) (z 2) := by
    rw [bill_next,bill_next,bill_zero,zero_add] at hh
    exact hh
  have h₀ := (reach_line (n+2) (z 0)).trans (translated n hw)
  unfold allowance at hr
  have h₁ := (raise h₀ (b := r) (by omega)).trans (rev (raise (align hh ha) (by omega)))
  exact h₁.trans (rev (hxy.trans hyz))

theorem connect (hn : 2 ≤ n) (hr : allowance n ≤ r) (hx : bill n x ≤ r) (hy : bill n y ≤ r) :
    Path n r x y := (rev (reachable hn hr hx)).trans (reachable hn hr hy)

end Mettapedia.Combinatorics.WitnessRigidity.ConnectedRepair
