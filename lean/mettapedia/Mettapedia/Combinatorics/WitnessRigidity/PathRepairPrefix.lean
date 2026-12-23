import Mettapedia.Combinatorics.WitnessRigidity.PathRepairAscent
import Mathlib.Tactic.Ring

/-!
# Two extra clocks ahead of a translated suffix
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.PathRepair
open Finset
open scoped Classical
variable {n b i : ℕ} {x y z : Clock}


def finish : Clock := fun i => 2^i

def node (a b j : ℤ) (x : Clock) : Clock
  | 0 => a
  | 1 => b
  | i+2 => x i + j * 2^i

variable {a c d j : ℤ}

theorem bill_zero (x : Clock) : bill 0 x = 0 := by simp [bill]

theorem clean (n : ℕ) : bill n (0 : Clock) = 0 ∧ bill n finish = 0 := by
  induction n with
  | zero => exact ⟨bill_zero _,bill_zero _⟩
  | succ n ih =>
    rw [bill_next,bill_next,ih.1,ih.2]
    simp [finish,pow_succ,mul_comm]

theorem headroom (h : Advance n (radius n+1) x y) (hd : x 0 ≠ y 0) :
    bill n x ≤ radius n ∧ bill n y ≤ radius n := by
  cases n with
  | zero => simp [bill_zero]
  | succ n =>
    obtain ⟨hl,hr⟩ := h.protectedHead hd
    unfold radius
    omega

theorem node_drift (a c j : ℤ) (x : Clock) (i : ℕ) :
    drift (node a c j x) (i+2) = drift x i := by
  change (x (i+1) + j*2^(i+1)) - 2*(x i + j*2^i) = x (i+1)-2*x i
  rw [pow_succ]
  ring

theorem node_bill (a c j : ℤ) (x : Clock) (n : ℕ) :
    bill (n+2) (node a c j x) =
      (c-2*a).natAbs + (x 0+j-2*c).natAbs + bill n x := by
  induction n with
  | zero =>
    rw [bill_next,bill_next,bill_zero,bill_zero]
    simp [node]
  | succ n ih =>
    change bill (n+2+1) _ = _
    rw [bill_next,ih,bill_next n x,add_assoc]
    rw [← drift,← drift,node_drift]

theorem node_safe (hx : Safe n b x)
    (ha : 0 ≤ a ∧ a ≤ 1) (hl : (c-2*a).natAbs ≤ 1) (hr : (x 0+j-2*c).natAbs ≤ 1)
    (hu : (c-2*a).natAbs + (x 0+j-2*c).natAbs + bill n x ≤ b+1) :
    Safe (n+2) (b+1) (node a c j x) := by
  refine ⟨(node_bill ..).trans_le hu,?_,ha⟩
  rintro (_|_|i) hi
  · exact hl
  · simpa [drift,node] using hr
  rw [node_drift]
  exact hx.2.1 i (by omega)

end Mettapedia.Combinatorics.WitnessRigidity.PathRepair
