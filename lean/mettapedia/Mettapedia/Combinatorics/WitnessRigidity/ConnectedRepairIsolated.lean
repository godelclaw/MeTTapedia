import Mettapedia.Combinatorics.WitnessRigidity.ConnectedRepairClamp

/-!
# Local minima at the discrepancy ceiling
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.ConnectedRepair
open Finset PathRepair
open scoped Classical
variable {n k b i r d L : ℕ} {x y z : Clock}


def Quiet (n : ℕ) (x : Clock) :=
  drift x 0 = 0 ∧ drift x (n-1) = 0 ∧ fine n x ∧
    ∀ i, i+1 < n → (drift x i ≠ 0 → drift x (i+1) ≠ 0 → drift x i = drift x (i+1))

def Pinned (n r : ℕ) (x : Clock) :=
  bill n x ≤ r ∧ ∀ y, Step n r x y → ∀ i ≤ n, x i = y i

theorem internal (a c d s : ℤ)
    (ha : a.natAbs ≤ 1) (hc : c.natAbs ≤ 1)
    (he : a ≠ 0 → c ≠ 0 → a = c) (hs : s.natAbs ≤ 1) (hh : s ≠ 0)
    (hd : d = a+s) :
    a.natAbs + c.natAbs < d.natAbs + (c-2*s).natAbs := by
  omega

theorem quiet (hn : 2 ≤ n) (hq : Quiet n x) (h : Near n x y) (hy : bill n y ≤ bill n x) :
    ∀ j ≤ n, x j = y j := by
  obtain ⟨hl,hr,hf,hs⟩ := hq
  obtain ⟨i,hi,hu,ha⟩ := h
  suffices hh : x i = y i by
    intro j hj
    by_cases he : j = i
    · rwa [he]
    exact ha j hj he
  by_contra he
  by_cases hh : i = n
  · subst i
    obtain _|n := n
    · omega
    have hc (j) (hj : j ≤ n) := ha j (by omega) (by omega)
    rw [bill_next,bill_next,congr_bill hc,hc n le_rfl] at hy
    rw [Nat.add_sub_cancel,drift,hc n le_rfl] at hr
    omega
  have ht := tail (show i+1 ≤ n by omega) (x := x) (y := y) (fun j hj h => ha j h (by omega))
  have hd := ha (i+1) (by omega) (by omega)
  cases i with
  | zero =>
    rw [bill_next,bill_next 0 y,bill_zero,bill_zero,hd] at ht
    rw [drift,hd] at hl
    omega
  | succ i =>
    have hc (j) (hj : j ≤ i) := ha j (by omega) (by omega)
    have h₁ := hf i (by omega)
    have h₂ := hf (i+1) (by omega)
    have h₃ := hs i (by omega)
    have hw := internal _ _ (y (i+1)-2*y i) _ h₁ h₂ h₃ hu (by omega)
      (by rw [drift,hc i le_rfl]; omega)
    rw [bill_next,bill_next i x,bill_next (i+1) y,bill_next i y,congr_bill hc,
      hc i le_rfl,hd] at ht
    simp only [drift,hc i le_rfl,hd] at hw
    omega

end Mettapedia.Combinatorics.WitnessRigidity.ConnectedRepair
