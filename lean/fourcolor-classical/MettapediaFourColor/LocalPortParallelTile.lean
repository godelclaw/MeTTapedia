import MettapediaFourColor.LocalPortParallelAddress

/-!
# Striped masks for a single prescribed colour
-/
namespace FourColor.Augment.Local.Port.Wheel.Parallel
open SimpleGraph Mettapedia.GraphTheory.FourColor
open FourColor.Augment.Local.Port.Dual RimWord
open Crown (ink)
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
variable {k : ℕ} [NeZero k]

def ones (n : ℕ) := (1 <<< n) - 1
def full (k : ℕ) := ones (size k)

theorem read_ones (n j : ℕ) : (ones n).testBit j = true ↔ j < n := by
  simp [ones,Nat.shiftLeft_eq]

theorem read_full (w : Word k) : Read (full k) w :=
  (read_ones _ _).mpr (short w)

def tile (m len : ℕ) : ℕ → ℕ
  | 0 => m
  | t+1 => let u := tile m len t; u ||| (u <<< (len * 2^t))

theorem tiles {m len : ℕ} (limit : ∀ j, (m.testBit j = true) → j < len)
    (t n r : ℕ) (hn : n < len) :
    (tile m len t).testBit (n + len*r) = true ↔ r < 2^t ∧ m.testBit n = true := by
  induction t generalizing r with
  | zero =>
    rw [tile,pow_zero]
    cases r with
    | zero => simp
    | succ r =>
      have lt : len ≤ n + len * (r+1) := by rw [Nat.mul_succ]; omega
      exact iff_of_false (fun h => lt.not_gt (limit _ h)) (fun h => by omega)
  | succ t ih =>
    rw [tile,Nat.testBit_or,Nat.testBit_shiftLeft,Bool.or_eq_true,Bool.and_eq_true,
      decide_eq_true_eq,ih,pow_succ]
    by_cases h : r < 2^t
    · have lt := Nat.mul_le_mul_left len h
      rw [Nat.mul_succ] at lt
      have ne : ¬ n + len * r ≥ len * 2^t := by omega
      simp only [ne,false_and,or_false,h,true_and,show r < 2^t * 2 by omega]
    · have le := Nat.mul_le_mul_left len (le_of_not_gt h)
      have eq : n + len*r - len*2^t = n + len*(r-2^t) := by
        rw [Nat.mul_sub]; omega
      rw [eq,ih]
      simp only [h,false_and,false_or,show n + len*r ≥ len*2^t by omega,true_and]
      exact and_congr_left' (by omega)

def cell (i : Fin k) (x : Ink) : ℕ :=
  if i = 0 then if x = 0 then full k else 0
  else let u := pitch i
       tile (ones u <<< (u * code x)) (u*4) (2 * (k-1-i.val))

theorem read_cell (w : Word k) (hw : w 0 = 0) (i : Fin k) (x : Ink) :
    Read (cell i x) w ↔ w i = x := by
  by_cases e : i = 0
  · subst i
    rw [cell,ite_eq_left rfl,hw]
    by_cases b : x = 0
    · simp [b,read_full]
    simp [b,Read,Ne.symm b]
  have lt : 0 < i.val := Nat.pos_of_ne_zero (fun t => e (Fin.ext t))
  have pos : 0 < pitch i := by unfold pitch; positivity
  have inside (y : Ink) : pitch i * code y + pitch i ≤ pitch i * 4 := by
    simpa [Nat.mul_succ] using Nat.mul_le_mul_left (pitch i) (small y)
  obtain ⟨r,b⟩ := block w i e
  have dim : pitch i * 4 * 2^(2*(k-1-i.val)) = size k := by
    unfold pitch size
    rw [pow_mul,show 2^2 = (4:ℕ) by decide,← pow_succ,← pow_add]
    congr 1; omega
  have lim : r < 2^(2*(k-1-i.val)) := by
    by_contra! h
    have le := Nat.mul_le_mul_left (pitch i * 4) h
    rw [dim] at le
    have := short w
    omega
  have localBound : write w (i.val-1) < pitch i := bound _ _
  have smallBlock : write w (i.val-1) + pitch i * code (w i) < pitch i * 4 := by
    have := inside (w i)
    omega
  have limit (j : ℕ) (h : (ones (pitch i) <<< (pitch i * code x)).testBit j = true) :
      j < pitch i * 4 := by
    rw [Nat.testBit_shiftLeft,Bool.and_eq_true,read_ones] at h
    have := inside x
    omega
  unfold Read
  rw [cell,ite_eq_right e,b,tiles limit _ _ _ smallBlock,and_iff_right lim,
    Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq,read_ones]
  rcases lt_trichotomy (code (w i)) (code x) with h|h|h
  · have le := Nat.mul_le_mul_left (pitch i) h
    rw [Nat.mul_succ] at le
    exact iff_of_false (fun _ => by omega) (fun u => h.ne ((inject _ _).mpr u))
  · simp [(inject _ _).mp h,localBound]
  · have le := Nat.mul_le_mul_left (pitch i) h
    rw [Nat.mul_succ] at le
    exact iff_of_false (fun _ => by omega) (fun u => h.ne ((inject _ _).mpr u.symm))

end
end FourColor.Augment.Local.Port.Wheel.Parallel
