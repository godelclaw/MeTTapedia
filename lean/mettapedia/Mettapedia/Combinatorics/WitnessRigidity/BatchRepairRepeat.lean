import Mettapedia.Combinatorics.WitnessRigidity.BatchRepairStep

/-!
# Repeating the same sequence of batches
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.BatchRepair
open Finset PathRepair
open scoped Classical
variable {n k b i r d L : ℕ} {x y z : Clock}


structure Across (n r L : ℕ) (x y : Clock) : Prop where
  left : Accurate n r x
  right : Accurate n r y
  grows : ∀ i ≤ n, x i ≤ y i
  size : distance₁ n x y ≤ L

theorem translate_accurate (k : ℕ) (hx : Safe n r x) : Accurate n r (full k+x) := by
  refine ⟨?_,fun i hi => by rw [translate]; exact hx.2.1 i hi⟩
  simpa only [bill,translate] using hx.1

theorem translate_batch (k : ℕ) (h : Batch n r L x y) :
    Across n r L (full k+x) (full k+y) := by
  refine ⟨translate_accurate _ h.left,translate_accurate _ h.right,
    fun i hi => add_le_add_right (h.grows i hi) _,?_⟩
  simpa [distance₁] using h.size

theorem translate_path (k : ℕ) (h : Sweep n r L x y) :
    Relation.TransGen (Across n r L) (full k+x) (full k+y) := by
  induction h with
  | single h => exact .single (translate_batch k h)
  | tail _ h ih => exact ih.tail (translate_batch k h)

theorem repeat_sweep (h : Sweep n r L 0 finish) (hk : 0 < k) :
    Relation.TransGen (Across n r L) 0 (full k) := by
  have hh (j) : Relation.TransGen (Across n r L) (full j) (full (j+1)) := by
    have he : full (j+1) = full j + finish := by ext i; simp [full,add_mul]
    rw [he]
    simpa using translate_path j h
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases hz : k = 0
    · subst k
      have he : full 0 = 0 := by ext i; simp [full]
      simpa only [he] using hh 0
    exact (ih (by omega)).trans (hh k)

end Mettapedia.Combinatorics.WitnessRigidity.BatchRepair
