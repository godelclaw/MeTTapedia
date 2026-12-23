import Mettapedia.Combinatorics.WitnessRigidity.PathRepairRevision

/-!
# Unit paths of bounded total discrepancy on integer clock vectors
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.ConnectedRepair
open Finset PathRepair
open scoped Classical
variable {n k b i r d L : ℕ} {x y z : Clock}


def Step (n r : ℕ) (x y : Clock) :=
  bill n x ≤ r ∧ bill n y ≤ r ∧ Near n x y

abbrev Path (n r : ℕ) := Relation.TransGen (Step n r)

theorem one (hx : bill n x ≤ r) (hy : bill n y ≤ r) (h : Near n x y) :
    Path n r x y := .single ⟨hx,hy,h⟩

theorem rev (h : Path n r x y) : Path n r y x := by
  induction h with
  | single h => exact one h.2.1 h.1 h.2.2.symm
  | tail _ h ih => exact (one h.2.1 h.1 h.2.2.symm).trans ih

theorem raise (h : Path n r x y) (hr : r ≤ b) : Path n b x y := by
  induction h with
  | single h => exact one (h.1.trans hr) (h.2.1.trans hr) h.2.2
  | tail _ h ih => exact ih.trans (one (h.1.trans hr) (h.2.1.trans hr) h.2.2)

theorem same (h : ∀ i ≤ n, x i = y i) (hx : bill n x ≤ r) : Path n r x y :=
  one hx ((congr_bill h).symm.trans_le hx)
    ⟨0,Nat.zero_le _,by rw [h _ (Nat.zero_le _)]; simp,fun i hi _ => h i hi⟩

theorem wait (hx : bill n x ≤ r) : Path n r x x := same (fun _ _ => rfl) hx

def fine (n : ℕ) (x : Clock) := ∀ i < n, (drift x i).natAbs ≤ 1

theorem fine.bound (hf : fine n x) : bill n x ≤ n := by
  unfold bill
  simpa only [sum_const,card_range,smul_eq_mul,mul_one] using
    sum_le_sum (s := range n) (f := fun i => (drift x i).natAbs) (g := fun _ => 1)
      (fun i hi => hf i (mem_range.mp hi))

theorem fine.step (hx : fine n x) (hy : fine n y) (h : Near n x y) :
    Path n n x y := one hx.bound hy.bound h

end Mettapedia.Combinatorics.WitnessRigidity.ConnectedRepair
