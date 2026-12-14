import MettapediaFourColor.SphericalTurns

/-!
# Two column blocks and a band extension

C and D label the pole triangles. A and B label the two triangles
in each cell of a band. The blocks XY and XZT have the same external
contributions. Each block balances both poles, so they concatenate.
The band extension pairs a lower triangle with the next upper one
across an actual horizontal rim edge. Two extensions rotate one column.
-/
namespace FourColor.CylinderSignSeed

open Equiv SphericalTurns
noncomputable section

variable {I : Type*} [Fintype I] (c : Perm I)

structure Seed where
  C : I → K
  A : I → K
  B : I → K
  D : I → K
  nz : ∀ i, C i ≠ 0 ∧ A i ≠ 0 ∧ B i ≠ 0 ∧ D i ≠ 0
  north : ∑ i, C i = 0
  south : ∑ i, D i = 0
  top : ∀ i, C i + C (c i) + A i + A (c i) + B i = 0
  bottom : ∀ i, D i + D (c i) + B i + B (c i) + A (c i) = 0

variable {c}

/-- A turn of the whole signed boundary. The near cap in the new
seed is virtual, and is only used to verify the transfer. -/
def advance (p : Seed c) : Seed c where
  C i := -p.D i
  A i := -p.B i
  B i := -p.A (c i)
  D i := -p.C (c i)
  nz i := ⟨neg_ne_zero.mpr (p.nz i).2.2.2,neg_ne_zero.mpr (p.nz i).2.2.1,
    neg_ne_zero.mpr (p.nz _).2.1,neg_ne_zero.mpr (p.nz _).1⟩
  north := by rw [Finset.sum_neg_distrib,p.south,neg_zero]
  south := by rw [Finset.sum_neg_distrib,Equiv.sum_comp c p.C,p.north,neg_zero]
  top i := by rw [← neg_add,← neg_add,← neg_add,← neg_add,p.bottom,neg_zero]
  bottom i := by rw [← neg_add,← neg_add,← neg_add,← neg_add,p.top,neg_zero]

def layer (p : Seed c) : ℕ → Seed c
  | 0 => p
  | k+1 => advance (layer p k)

theorem shift (p : Seed c) (k : ℕ) (i : I) :
    (layer p (k+2)).A i = (layer p k).A (c i) ∧
    (layer p (k+2)).B i = (layer p k).B (c i) := by
  simp [layer,advance]

/-- At each interior vertex two horizontal pairs cancel and the two
remaining tips carry opposite signs. -/
theorem cancel (p : Seed c) (i : I) :
    (advance p).A (c i) + (advance p).B i + (advance p).A i +
      p.B i + p.A (c i) + p.B (c i) = 0 := by
  simp only [advance]
  abel

inductive Column
  | X | Y | Z | T

open Column

def cap : Column → K
  | Y => -1
  | _ => 1

def upper : Column → K
  | Z => -1
  | _ => 1

def lower : Column → K
  | T => -1
  | _ => 1

inductive Join : Column → Column → Prop
  | xy : Join X Y
  | yx : Join Y X
  | xz : Join X Z
  | zt : Join Z T
  | tx : Join T X

theorem join_sound {a b} (h : Join a b) :
    cap a + cap b + upper a + upper b + lower a = 0 ∧
    cap a + cap b + lower a + lower b + upper b = 0 := by
  cases h <;> decide +kernel

/-- An open sequence starting at X and ending at a legal predecessor
of X. The index n counts all columns except the first. -/
structure Word (n : ℕ) where
  w : Fin (n+1) → Column
  first : w 0 = X
  last : Join (w (Fin.last n)) X
  adj : ∀ i : Fin n, Join (w i.castSucc) (w i.succ)
  balanced : ∑ i, cap (w i) = 0

def two : Word 1 where
  w := ![X,Y]
  first := rfl
  last := .yx
  adj i := by fin_cases i; exact .xy
  balanced := by rw [Fin.sum_univ_two]; decide +kernel

def three : Word 2 where
  w := ![X,Z,T]
  first := rfl
  last := .tx
  adj i := by
    fin_cases i
    · exact .xz
    · exact .zt
  balanced := by rw [Fin.sum_univ_three]; decide +kernel

def prepend {n : ℕ} (p : Word n) : Word (n+2) where
  w := Fin.cons X (Fin.cons Y p.w)
  first := rfl
  last := by
    rw [show Fin.last (n+2) = (Fin.last n).succ.succ from rfl,Fin.cons_succ,Fin.cons_succ]
    exact p.last
  adj i := by
    refine Fin.cases ?_ (fun j => ?_) i
    · exact .xy
    refine Fin.cases ?_ (fun l => ?_) j
    · simp only [Fin.castSucc_succ, Fin.castSucc_zero, Fin.cons_succ, Fin.cons_zero,p.first]
      exact .yx
    · simp only [Fin.castSucc_succ,Fin.cons_succ]
      exact p.adj l
  balanced := by
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
    simp only [Fin.cons_zero,Fin.cons_succ,p.balanced]
    decide +kernel

def word : (n : ℕ) → Word (n+1)
  | 0 => two
  | 1 => three
  | n+2 => prepend (word n)

theorem circular {n : ℕ} (p : Word n) (i : Fin (n + 1)) :
    Join (p.w i) (p.w (finRotate (n+1) i)) := by
  refine Fin.lastCases ?_ (fun j => ?_) i
  · rw [finRotate_last, p.first]
    exact p.last
  · have eq : finRotate (n+1) j.castSucc = j.succ := finRotate_of_lt j.isLt
    rw [eq]
    exact p.adj j

def start (n : ℕ) : Seed (finRotate (n+2)) where
  C i := cap ((word n).w i)
  A i := upper ((word n).w i)
  B i := lower ((word n).w i)
  D i := cap ((word n).w i)
  nz i := by cases (word n).w i <;> decide +kernel
  north := (word n).balanced
  south := (word n).balanced
  top i := (join_sound (circular (word n) i)).1
  bottom i := (join_sound (circular (word n) i)).2

end
end FourColor.CylinderSignSeed
