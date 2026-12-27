import MettapediaFourColor.LocalPortTernaryAddress

/-!
# Masks for one ternary edge difference
-/
namespace FourColor.Augment.Local.Port.Wheel.Parallel
open SimpleGraph Mettapedia.GraphTheory.FourColor
open FourColor.Augment.Local.Port.Dual RimWord
open Crown (ink)
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
variable {k : ℕ} [NeZero k]

namespace Ternary

def full (k : ℕ) := ones (size k)

theorem read_full (w : Word k) : Read (full k) w :=
  (read_ones _ _).mpr (short w)

def cell (i : Fin k) (x : Ink) : ℕ :=
  if i = 0 then if x = 0 then full k else 0
  else if x = 0 then 0
  else let u := pitch i
       full k &&& tile (ones u <<< (u * digit x)) (u*3) ((3^(k-1-i.val)).log2 + 1)

theorem read_cell (w : Word k) (hw : Good w) (i : Fin k) (x : Ink) :
    Read (cell i x) w ↔ w i = x := by
  by_cases e : i = 0
  · subst i
    rw [cell,ite_eq_left rfl,hw.1]
    by_cases b : x = 0
    · simp [b,read_full]
    simp [b,Read,Ne.symm b]
  by_cases z : x = 0
  · subst x
    simp [cell,e,Read,hw.2 i e]
  have lt : 0 < i.val := Nat.pos_of_ne_zero (fun t => e (Fin.ext t))
  have pos : 0 < pitch i := by unfold pitch; positivity
  have inside (y : Ink) : pitch i * digit y + pitch i ≤ pitch i * 3 := by
    simpa [Nat.mul_succ] using Nat.mul_le_mul_left (pitch i) (small y)
  obtain ⟨r,b⟩ := block w i e
  have dim : pitch i * 3 * 3^(k-1-i.val) = size k := by
    unfold pitch size
    rw [← pow_succ,← pow_add]
    congr 1; omega
  have top : r < 3^(k-1-i.val) := by
    by_contra! h
    have le := Nat.mul_le_mul_left (pitch i * 3) h
    rw [dim] at le
    have := short w
    omega
  have lim := top.trans Nat.lt_log2_self
  have localBound : write w (i.val-1) < pitch i := bound _ _
  have smallBlock : write w (i.val-1) + pitch i * digit (w i) < pitch i * 3 := by
    have := inside (w i)
    omega
  have limit (j : ℕ) (h : (ones (pitch i) <<< (pitch i * digit x)).testBit j = true) :
      j < pitch i * 3 := by
    rw [Nat.testBit_shiftLeft,Bool.and_eq_true,read_ones] at h
    have := inside x
    omega
  unfold Read
  have whole := read_full w
  unfold Read at whole
  rw [cell,ite_eq_right e,ite_eq_right z,Nat.testBit_and,whole,Bool.true_and,b,
    tiles limit _ _ _ smallBlock,and_iff_right lim,
    Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq,read_ones]
  rcases lt_trichotomy (digit (w i)) (digit x) with h|h|h
  · have le := Nat.mul_le_mul_left (pitch i) h
    rw [Nat.mul_succ] at le
    exact iff_of_false (fun _ => by omega) (fun u => h.ne ((faithful _ _ (hw.2 i e) z).mpr u))
  · simp [(faithful _ _ (hw.2 i e) z).mp h,localBound]
  · have le := Nat.mul_le_mul_left (pitch i) h
    rw [Nat.mul_succ] at le
    exact iff_of_false (fun _ => by omega) (fun u => h.ne ((faithful _ _ z (hw.2 i e)).mpr u.symm))

end Ternary
end
end FourColor.Augment.Local.Port.Wheel.Parallel
