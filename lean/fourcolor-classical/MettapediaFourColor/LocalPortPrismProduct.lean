import MettapediaFourColor.LocalPortPrismInterval

/-!
# An ordered product in any group

Keep only selected steps. Each step from colour x to y contributes
F(x)⁻¹ F(y), in that order. On a single level there are just two
colours. Every step there is a power of one element, with exponent
read by the integer score.
-/
namespace FourColor.Augment.Local.Port.Dual.Prism
open Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
variable {s : ℕ → Bool} {v u : ℕ → ℤ} {l i j n : ℕ}

abbrev axis : Ink := (1,0)
abbrev test : Ink := (0,1)
abbrev row (x : Ink) := bit axis x
abbrev col (x : Ink) := height (bit test x)

variable {G : Type*} [Group G] {x : ℕ → Ink}

def piece (F : Ink → G) (b : Bool) (x y : Ink) :=
  if b then (F x)⁻¹ * F y else 1

def word (F : Ink → G) (s : ℕ → Bool) (x : ℕ → Ink) (i j : ℕ) :=
  ((List.range' i (j-i)).map fun t => piece F (s t) (x t) (x (t+1))).prod

def gen (F : Ink → G) (b : F2) := (F (0,b))⁻¹ * F (1,b)

theorem word.cut (F : Ink → G) (s : ℕ → Bool) (x : ℕ → Ink) (li : l ≤ i) (ij : i ≤ j) :
    word F s x l j = word F s x l i * word F s x i j := by
  have join : List.range' l (j-l) = List.range' l (i-l) ++ List.range' i (j-i) := by
    simpa only [show l + (i-l) = i by omega, show i - l + (j-i) = j - l by omega] using
      (List.range'_append_1 (s := l) (m := i-l) (n := j-i)).symm
  unfold word
  rw [join,List.map_append,List.prod_append]

theorem word.one (F : Ink → G) (s : ℕ → Bool) (x : ℕ → Ink) (i : ℕ) :
    word F s x i (i+1) = piece F (s i) (x i) (x (i+1)) := by
  simp [word,List.range'_succ]

theorem encode (F : Ink → G) (x : Ink) :
    F x = F (0,row x) * gen F (row x) ^ col x := by
  have bits : x = (0,row x) ∧ col x = 0 ∨ x = (1,row x) ∧ col x = 1 :=
    (show ∀ x : Ink, x = (0,row x) ∧ col x = 0 ∨ x = (1,row x) ∧ col x = 1
      by decide +kernel) _
  rcases bits with ⟨eq,h⟩|⟨eq,h⟩
  · rw [h,zpow_zero,mul_one]; exact congrArg F eq
  rw [h,zpow_one,gen,mul_inv_cancel_left]; exact congrArg F eq

theorem on_row (F : Ink → G) (b : Bool) {x y : Ink} (same : row x = row y) :
    piece F b x y = gen F (row x) ^ rise b (col x) (col y) := by
  cases b
  · simp [piece,rise]
  change (F x)⁻¹ * F y = gen F (row x) ^ (col y - col x)
  rw [encode F x,encode F y,← same,mul_inv_rev, mul_assoc,inv_mul_cancel_left,
    sub_eq_neg_add,zpow_add,zpow_neg]

theorem piece.chain (F : Ink → G) (b : Bool) (x y z : Ink) :
    piece F b x y * piece F b y z = piece F b x z := by
  cases b <;> simp [piece,mul_assoc]

theorem rise.chain (b : Bool) (x y z : ℤ) :
    rise b x y + rise b y z = rise b x z := by
  cases b <;> simp [rise]

end
end FourColor.Augment.Local.Port.Dual.Prism
