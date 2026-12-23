import Mettapedia.Combinatorics.WitnessRigidity.ConnectedRepairAlign

/-!
# Translation and reflection preserve unit paths
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.ConnectedRepair
open Finset PathRepair
open scoped Classical
variable {n k b i r d L : ℕ} {x y z : Clock}
variable {a c e : ℤ}


theorem line_drift (a : ℤ) (x : Clock) (i : ℕ) :
    drift (line a + x) i = drift x i := by
  simp only [drift,Pi.add_apply,line,pow_succ]
  ring

theorem shift (a : ℤ) (h : Step n r x y) : Step n r (line a + x) (line a + y) := by
  obtain ⟨hl,hr,i,hi,he,ha⟩ := h
  refine ⟨by simpa only [bill,line_drift] using hl,by simpa only [bill,line_drift] using hr,
    ⟨i,hi,by simpa using he,fun j hj hji => by simp [ha j hj hji]⟩⟩

theorem offset (a : ℤ) (h : Path n r x y) : Path n r (line a + x) (line a + y) := by
  induction h with
  | single h => exact .single (shift a h)
  | tail _ h ih => exact ih.tail (shift a h)

theorem negative (x : Clock) (n : ℕ) : bill n (-x) = bill n x := by
  have he (i) : drift (-x) i = -drift x i := by
    simp only [drift,Pi.neg_apply]
    ring
  simp only [bill,he,Int.natAbs_neg]

theorem flip (h : Step n r x y) : Step n r (-x) (-y) := by
  obtain ⟨hl,hr,i,hi,he,ha⟩ := h
  refine ⟨(negative ..).trans_le hl,(negative ..).trans_le hr,
    ⟨i,hi,?_,fun j hj hji => by simp [ha j hj hji]⟩⟩
  simp only [Pi.neg_apply]
  omega

theorem reflect (h : Path n r x y) : Path n r (-x) (-y) := by
  induction h with
  | single h => exact .single (flip h)
  | tail _ h ih => exact ih.tail (flip h)

theorem from_zero (h : Path n r 0 x) : Path n r 0 (-x) := by
  simpa only [neg_zero] using reflect h

theorem from_schedule (h : Route n r x y) : Path n r x y := by
  induction h with
  | single h => exact one h.left.1 h.right.1 h.tick.near
  | tail _ h ih => exact ih.trans (one h.left.1 h.right.1 h.tick.near)

end Mettapedia.Combinatorics.WitnessRigidity.ConnectedRepair
