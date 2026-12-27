import MettapediaFourColor.StraightPoleRings
import MettapediaFourColor.LocalPortAllFive

/-!
# A two-row colouring with one distinguished column
-/
namespace FourColor.Augment.Local.Straight.Surround
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open ExceptionalCoreOrientation ExceptionalOverlap EvenWheelBoundaryReading
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
variable {W : Type} {G : SimpleGraph W} [G.LocallyFinite] {R : Data G}
  {x y : W}

open Port Port.Dual RimWord Port.Wheel
open Fin.NatCast
variable {n : ℕ}

/-- The order on the four colours is arbitrary. Keep c at the
opposite pole and put a at the opened one. In column i the petal
sees both its own seam and the next seam. -/
def column (a b c d : Ink) (m i : ℕ) : Ink × Ink :=
  if i = 0 then (b,d)
  else (if i % 2 = m % 2 then d else c, if i % 2 = 1 then a else b)

def step_ok (a c : Ink) (x y : Ink × Ink) :=
  x.1 ≠ a ∧ x.2 ≠ c ∧ x.1 ≠ x.2 ∧ x.1 ≠ y.2 ∧ x.1 ≠ y.1 ∧ x.2 ≠ y.2

theorem column_step (a b c d : Ink)
    (ac : a ≠ c) (bc : b ≠ c) (dc : d ≠ c) (ab : a ≠ b) (ad : a ≠ d) (bd : b ≠ d)
    (m i j : ℕ) (size : 5 ≤ m)
    (next : j = i + 1 ∧ j < m ∨ i + 1 = m ∧ j = 0) :
    step_ok a c (column a b c d m i) (column a b c d m j) := by
  unfold column
  split_ifs <;> first | omega | simp [step_ok,ac,bc,dc,ab,ad,bd,ac.symm,bc.symm,
    dc.symm,ab.symm,ad.symm,bd.symm]

theorem rim_choice (n : ℕ) (c : Ink) :
    ∃ t : Word (n + 5), (∀ i, t i ≠ c) ∧ RimWord.Proper t ∧ (Thread.shell n).Ready t := by
  have room : ∀ s : Ink, ∃ a b d : Ink,
      a ≠ s ∧ b ≠ s ∧ d ≠ s ∧ a ≠ b ∧ a ≠ d ∧ b ≠ d := by decide
  obtain ⟨a,b,d,ac,bc,dc,ab,ad,bd⟩ := room c
  let row (i : Index n) := column a b c d (n + 5) i.val
  have ok (i : Index n) : step_ok a c (row i) (row (i + 1)) := by
    apply column_step _ _ _ _ ac bc dc ab ad bd _ _ _ (by omega)
    rw [Fin.val_add_one]
    split
    next h =>
      right
      rw [h,Fin.val_last]
      exact ⟨rfl,rfl⟩
    next h =>
      left
      have ne : i.val ≠ n + 4 := fun e => h (Fin.ext e)
      exact ⟨rfl,by omega⟩
  refine ⟨fun i => (row i).2,fun i => (ok i).2.1,fun i => (ok i).2.2.2.2.2,
    a,fun i => (row i).1,?_⟩
  intro i
  refine ⟨(ok i).1,(ok i).2.2.2.2.1,?_⟩
  intro r
  change (row i).1 ≠ (row (i + (r.val : Index n))).2
  have small : r.val < 2 := r.isLt
  rcases show r.val = 0 ∨ r.val = 1 by omega with h|h
  · rw [h,Nat.cast_zero,add_zero]
    exact (ok i).2.2.1
  rw [h,Nat.cast_one]
  exact (ok i).2.2.2.1

end
end FourColor.Augment.Local.Straight.Surround
