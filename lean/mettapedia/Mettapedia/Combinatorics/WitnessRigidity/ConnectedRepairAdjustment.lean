import Mettapedia.Combinatorics.WitnessRigidity.ConnectedRepairBasics

/-!
# A large drift can always be decreased strictly by one edit
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.ConnectedRepair
open Finset PathRepair
open scoped Classical
variable {n k b i r d L : ℕ} {x y z : Clock}


def adjust (x : Clock) (i : ℕ) (s : ℤ) := fun j => if j = i then x j+s else x j

theorem adjust_near (x : Clock) (hi : i ≤ n) {s : ℤ} (hs : s.natAbs ≤ 1) :
    Near n x (adjust x i s) := by
  refine ⟨i,hi,by simpa [adjust] using hs,fun j _ hj => by simp [adjust,hj]⟩

theorem tail (hi : i ≤ n) (h : ∀ j, i ≤ j → j ≤ n → x j = y j) :
    bill n y + bill i x = bill n x + bill i y := by
  induction n, hi using Nat.le_induction with
  | base => omega
  | succ n hi ih =>
    have hh := ih (fun j hj he => h j hj (by omega))
    rw [bill_next,bill_next n x,h n hi (by omega),h (n+1) (by omega) le_rfl]
    omega

theorem lower_cost (x : Clock) (hi : i < n) {s : ℤ} (hs : s.natAbs ≤ 1)
    (he : (drift x i - 2*s).natAbs + 2 ≤ (drift x i).natAbs) :
    bill n (adjust x i s) < bill n x := by
  let y := adjust x i s
  have ha (j) (hj : j ≠ i) : x j = y j := by simp [y,adjust,hj]
  have hb : y i = x i + s := by simp [y,adjust]
  have ht := tail hi (x := x) (y := y) (fun j hj _ => ha j (by omega))
  have hc : bill i y ≤ bill i x + 1 := by
    cases i with
    | zero => simp [bill_zero]
    | succ i =>
      have hd (j) (hj : j ≤ i) := ha j (by omega)
      rw [bill_next,bill_next i x,← congr_bill hd,← hd i le_rfl]
      omega
  change bill n y < _
  rw [bill_next i x,bill_next i y,← ha (i+1) (by omega)] at ht
  unfold drift at he
  omega

theorem improve (x : Clock) (hh : ¬ fine n x) :
    ∃ y, Near n x y ∧ bill n y < bill n x := by
  unfold fine at hh
  push Not at hh
  obtain ⟨i,hi,h⟩ := hh
  by_cases ha : 0 ≤ drift x i
  · exact ⟨_,adjust_near x hi.le (s := 1) (by decide),lower_cost x hi (by decide) (by omega)⟩
  exact ⟨_,adjust_near x hi.le (s := -1) (by decide),lower_cost x hi (by decide) (by omega)⟩

end Mettapedia.Combinatorics.WitnessRigidity.ConnectedRepair
