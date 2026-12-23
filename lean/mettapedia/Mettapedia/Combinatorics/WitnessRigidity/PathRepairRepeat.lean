import Mettapedia.Combinatorics.WitnessRigidity.PathRepairTraversal

/-!
# Repeating the traversal at arbitrary integer scale
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.PathRepair
open Finset
open scoped Classical
variable {n b i : ℕ} {x y z : Clock}


def Accurate (n b : ℕ) (x : Clock) :=
  bill n x ≤ b ∧ ∀ i < n, (drift x i).natAbs ≤ 1

def Moves (n b : ℕ) (x y : Clock) :=
  Accurate n b x ∧ Accurate n b y ∧ Tick n x y

def full (k : ℕ) : Clock := fun i => k*finish i

theorem translate (k : ℕ) (x : Clock) (i : ℕ) :
    drift (full k + x) i = drift x i := by
  simp only [drift,full,Pi.add_apply,finish,pow_succ]
  ring

theorem move (k : ℕ) (h : Advance n b x y) : Moves n b (full k + x) (full k + y) := by
  have ht (x : Clock) (h : Safe n b x) : Accurate n b (full k + x) := by
    refine ⟨?_,fun i hi => by rw [translate]; exact h.2.1 i hi⟩
    simpa [bill,translate] using h.1
  refine ⟨ht _ h.left,ht _ h.right,?_⟩
  obtain ⟨i,hi,he,ha⟩ := h.tick
  exact ⟨i,hi,by simp [he,add_assoc],fun j hj hji => by simp [ha j hj hji]⟩

theorem repeat_head (n k : ℕ) :
    Relation.TransGen (Moves n (radius n+1)) (full k) (full (k+1)) := by
  have ht : full (k+1) = full k + finish := by
    ext i
    simp [full,add_mul]
  have lift' (x y) (h : Route n (radius n+1) x y) :
      Relation.TransGen (Moves n (radius n+1)) (full k+x) (full k+y) := by
    induction h with
    | single h => exact .single (move k h)
    | tail _ h ih => exact ih.tail (move k h)
  rw [ht]
  simpa using lift' _ _ (schedule n)

theorem repeat_route (n : ℕ) {k : ℕ} (hk : 0 < k) :
    Relation.TransGen (Moves n (radius n+1)) 0 (full k) := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases h : k = 0
    · subst k
      have hh : full 0 = 0 := by ext; simp [full]
      simpa only [hh] using repeat_head n 0
    exact (ih (by omega)).trans (repeat_head n k)

end Mettapedia.Combinatorics.WitnessRigidity.PathRepair
