import Mathlib.Tactic

/-!
# Row interfaces of a finite triangular cylinder

A cylinder with k+2 rows has k+1 bands. These elementary index identities
identify the two actual rows incident to each band and the neighbouring
band across an internal ring.
-/

namespace FourColor.CylinderDarts

abbrev Row (k : ℕ) := Fin (k + 2)
abbrev Band (k : ℕ) := Fin (k + 1)

def lower {k : ℕ} (r : Band k) : Row k := r.castSucc
def upper {k : ℕ} (r : Band k) : Row k := r.succ

def previous {k : ℕ} (r : Band k) (positive : r.val ≠ 0) : Band k :=
  ⟨r.val - 1, by have bound := r.isLt; omega⟩

def next {k : ℕ} (r : Band k) (beforeLast : r.val ≠ k) : Band k :=
  ⟨r.val + 1, by have bound := r.isLt; omega⟩

theorem lower_ne_upper {k : ℕ} (r : Band k) : lower r ≠ upper r := by
  intro equal
  have values := congrArg Fin.val equal
  change r.val = r.val + 1 at values
  omega

theorem previous_not_last {k : ℕ} (r : Band k) (positive : r.val ≠ 0) :
    (previous r positive).val ≠ k := by
  have bound := r.isLt
  dsimp [previous]
  omega

theorem next_positive {k : ℕ} (r : Band k) (beforeLast : r.val ≠ k) :
    (next r beforeLast).val ≠ 0 := by simp [next]

theorem next_previous {k : ℕ} (r : Band k) (positive : r.val ≠ 0) :
    next (previous r positive) (previous_not_last r positive) = r := by
  apply Fin.ext
  simp only [next,previous,Fin.val_mk]
  omega

theorem previous_next {k : ℕ} (r : Band k) (beforeLast : r.val ≠ k) :
    previous (next r beforeLast) (next_positive r beforeLast) = r := by
  apply Fin.ext
  simp [next,previous]

theorem upper_previous {k : ℕ} (r : Band k) (positive : r.val ≠ 0) :
    upper (previous r positive) = lower r := by
  apply Fin.ext
  change r.val - 1 + 1 = r.val
  omega

theorem lower_next {k : ℕ} (r : Band k) (beforeLast : r.val ≠ k) :
    lower (next r beforeLast) = upper r := rfl

theorem lower_zero (k : ℕ) : lower (0 : Band k) = (0 : Row k) := rfl
theorem upper_last (k : ℕ) : upper (Fin.last k) = Fin.last (k + 1) := rfl

theorem eq_zero_of_val {k : ℕ} (r : Band k) (zero : r.val = 0) : r = 0 := Fin.ext zero
theorem eq_last_of_val {k : ℕ} (r : Band k) (last : r.val = k) : r = Fin.last k := Fin.ext last

end FourColor.CylinderDarts
