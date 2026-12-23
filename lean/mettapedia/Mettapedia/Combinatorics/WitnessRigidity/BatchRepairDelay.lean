import Mettapedia.Combinatorics.WitnessRigidity.BatchRepairStep

/-!
# Delay a schedule whose first clock stays at zero
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.BatchRepair
open Finset PathRepair
open scoped Classical
variable {n k b i r d L : ℕ} {x y z : Clock}


def delay (x : Clock) : Clock
  | 0 => 0
  | i+1 => x i

theorem delay_zero : delay 0 = 0 := by
  ext i
  cases i <;> rfl

theorem delay_bill (x : Clock) (n : ℕ) :
    bill (n+1) (delay x) = (x 0).natAbs + bill n x := by
  induction n with
  | zero =>
    rw [bill_next,bill_zero,bill_zero]
    simp [delay]
  | succ n ih =>
    rw [bill_next,ih,bill_next n x,add_assoc]
    rfl

theorem delay_safe (hx : Safe n 1 x) (h : x 0 = 0) : Safe (n+1) 1 (delay x) := by
  refine ⟨?_,?_,by change 0 ≤ (0:ℤ) ∧ (0:ℤ) ≤ 1; decide⟩
  · rw [delay_bill,h,Int.natAbs_zero,zero_add]
    exact hx.1
  rintro (_|i) hi
  · simp [drift,delay,h]
  exact hx.2.1 i (by omega)

def Early (n L : ℕ) (x y : Clock) := Batch n 1 L x y ∧ x 0 = 0 ∧ y 0 = 0

theorem later (h : Early n L x y) (hL : L ≤ b) : Early (n+1) b (delay x) (delay y) := by
  obtain ⟨hb,hx,hy⟩ := h
  refine ⟨⟨delay_safe hb.left hx,delay_safe hb.right hy,?_,?_,fun h => False.elim (h rfl)⟩,
    rfl,rfl⟩
  · rintro (_|i) hi
    · exact le_rfl
    exact hb.grows i (by omega)
  rw [prepend]
  change ((0:ℤ)-0).natAbs + distance₁ n x y ≤ b
  simpa using hb.size.trans hL

theorem push (h : Relation.TransGen (Early n L) x y) (hL : L ≤ b) :
    Relation.TransGen (Early (n+1) b) (delay x) (delay y) := by
  induction h with
  | single h => exact .single (later h hL)
  | tail _ h ih => exact ih.tail (later h hL)

end Mettapedia.Combinatorics.WitnessRigidity.BatchRepair
