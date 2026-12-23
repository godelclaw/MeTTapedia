import Mettapedia.Combinatorics.WitnessRigidity.BatchRepairCut

/-!
# Residual budget cannot close the gap at finer scales
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.BatchRepair
open Finset PathRepair
open scoped Classical
variable {n k b i r d L : ℕ} {x y z : Clock}


theorem slack (hx : lower r x) (hy : ¬ lower r y) :
    (1:ℤ)+r+r+x (2*r) ≤ bill (2*r) x + (bill (2*r) y:ℤ) + y (2*r) := by
  have ha := left_slack hx
  have hb := right_slack hy
  omega

theorem split (hr : 0 < r) (hx : lower r x) (hy : ¬ lower r y)
    (hu : bill (2*r) x ≤ r) (hv : bill (2*r) y ≤ r) :
    2 ≤ distance₁ (2*r) x y := by
  by_contra! hh
  have ha := slack hx hy
  obtain ⟨i,hi,he,h⟩ := adjacent (Nat.le_of_lt_succ hh)
  have he' : i = 2*r := by
    by_contra hn
    have := h (2*r) le_rfl (Ne.symm hn)
    omega
  subst i
  have hm : y (2*r) = x (2*r)+1 := by omega
  have hb : bill (2*r) x = bill (2*r) y := by omega
  generalize hd : 2*r = d at hm hb h
  obtain _|d := d
  · omega
  have ht (i) (hi : i ≤ d) := h i (by omega) (by omega)
  rw [bill_next,bill_next,congr_bill ht,ht d le_rfl] at hb
  omega

theorem initial_bill (x : Clock) {i j : ℕ} (h : i ≤ j) : bill i x ≤ bill j x :=
  sum_le_sum_of_subset_of_nonneg (range_mono h) (by intros; omega)

theorem spread (hx : lower r x) (hy : ¬ lower r y)
    (hu : bill (2*r+d) x ≤ r) (hv : bill (2*r+d) y ≤ r) :
    (2:ℤ)^d+r+r+x (2*r+d) ≤ bill (2*r+d) x + (bill (2*r+d) y:ℤ) + y (2*r+d) := by
  induction d with
  | zero => simpa only [pow_zero,Nat.add_zero] using slack hx hy
  | succ d ih =>
    rw [← Nat.add_assoc,bill_next] at hu hv
    have hh := ih (by omega) (by omega)
    rw [← Nat.add_assoc,pow_succ,bill_next,bill_next]
    omega

end Mettapedia.Combinatorics.WitnessRigidity.BatchRepair
