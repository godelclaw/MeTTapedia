import Mettapedia.Combinatorics.WitnessRigidity.ConnectedRepairAdjustment

/-!
# Reserve one unit of discrepancy for the first two links together
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.ConnectedRepair
open Finset PathRepair
open scoped Classical
variable {n k b i r d L : ℕ} {x y z : Clock}


theorem reduce {x : Clock} (hx : bill n x ≤ r) : ∃ y, Path n r x y ∧ fine n y := by
  by_cases hh : fine n x
  · exact ⟨x,wait hx,hh⟩
  obtain ⟨y,hy,hl⟩ := improve x hh
  have hb := hl.le.trans hx
  obtain ⟨z,hz,hf⟩ := reduce hb
  exact ⟨z,(one hx hb hy).trans hz,hf⟩
termination_by bill n x
decreasing_by exact hl

def After (n : ℕ) (x : Clock) := ∀ j, 2 ≤ j → j < n → (drift x j).natAbs ≤ 1

theorem focus (hn : 2 ≤ n) (hx : bill n x ≤ r) (hf : fine n x) :
    ∃ z, Path n r x z ∧ bill 2 z ≤ 1 ∧ After n z := by
  by_cases hh : bill 2 x ≤ 1
  · exact ⟨x,wait hx,hh,fun j _ hj => hf j hj⟩
  let s := x 2 - 2*x 1
  let u := (x 1+s)/2-x 0
  let y := adjust x 0 u
  let z := adjust y 1 s
  have ha : (x 1-2*x 0).natAbs ≤ 1 := hf 0 (by omega)
  have hb : s.natAbs ≤ 1 := hf 1 (by omega)
  have h₂ (w : Clock) : bill 2 w = (w 1-2*w 0).natAbs + (w 2-2*w 1).natAbs := by
    rw [bill_next,bill_next,bill_zero,zero_add]
  rw [h₂] at hh
  change ¬ (x 1-2*x 0).natAbs + s.natAbs ≤ 1 at hh
  have hu : u.natAbs ≤ 1 := by unfold u; omega
  have hz : bill 2 z ≤ 1 := by
    rw [h₂]
    simp only [z,y,adjust,show (1:ℕ) ≠ 0 by decide,show (2:ℕ) ≠ 0 by decide,
      show (2:ℕ) ≠ 1 by decide,show (0:ℕ) ≠ 1 by decide,↓reduceIte]
    unfold u s at *
    omega
  have he : bill 2 y ≤ bill 2 x := by
    rw [h₂,h₂]
    simp [y,adjust]
    unfold u
    omega
  have hy' (j) (hj : 2 ≤ j) : x j = y j := by simp [y,adjust,show j ≠ 0 by omega]
  have hz' (j) (hj : 2 ≤ j) : x j = z j := by
    simp [z,adjust,show j ≠ 1 by omega,hy' j hj]
  have hty := tail hn (fun j hj _ => hy' j hj)
  have htz := tail hn (fun j hj _ => hz' j hj)
  have hy : bill n y ≤ r := by omega
  have hw : bill n z ≤ r := by rw [h₂] at htz; unfold s at hh; omega
  refine ⟨z,(one hx hy (adjust_near _ (by omega) hu)).trans
    (one hy hw (adjust_near _ (by omega) hb)),hz,?_⟩
  intro j hj h
  rw [drift,← hz' j hj,← hz' _ (by omega)]
  exact hf j h

end Mettapedia.Combinatorics.WitnessRigidity.ConnectedRepair
