import MettapediaFourColor.TriangularColourFlux
import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex

/-!
# Boundary balance on actual triangular strip coordinates

The three edge inequalities include the diagonal of every cell. Summing
their triangular displacement identities proves a balance for arbitrary
strip dimensions, retaining both complete end profiles.
-/
namespace FourColor.TriangularStripFlux
open TriangularColourFlux
open scoped BigOperators

def hue (x y : ℕ) : Hue := ⟨(x + 2*y) % 3, Nat.mod_lt _ (by decide)⟩

structure Colouring (length width : ℕ) where
  value : ℕ → ℕ → Colour
  vertical : ∀ x ≤ length, ∀ y < width, value x y ≠ value x (y+1)
  horizontal : ∀ x < length, ∀ y ≤ width, value x y ≠ value (x+1) y
  diagonal : ∀ x < length, ∀ y < width, value x (y+1) ≠ value (x+1) y

/-- Restrict a complete ambient colouring to literal grid edges. Neither
an independent port witness nor a replacement colouring is selected. -/
def of_ambient {V : Type*} (G : SimpleGraph V) (C : G.Coloring Colour)
    (length width : ℕ) (site : ℕ → ℕ → V)
    (vertical : ∀ x ≤ length, ∀ y < width, G.Adj (site x y) (site x (y+1)))
    (horizontal : ∀ x < length, ∀ y ≤ width, G.Adj (site x y) (site (x+1) y))
    (diagonal : ∀ x < length, ∀ y < width, G.Adj (site x (y+1)) (site (x+1) y)) :
    Colouring length width where
  value := fun x y => C (site x y)
  vertical := fun x hx y hy => C.valid (vertical x hx y hy)
  horizontal := fun x hx y hy => C.valid (horizontal x hx y hy)
  diagonal := fun x hx y hy => C.valid (diagonal x hx y hy)

theorem hue_vertical (x y : ℕ) : hue x y ≠ hue x (y+1) := by
  intro same
  have := congrArg Fin.val same
  simp only [hue] at this
  omega

theorem hue_horizontal (x y : ℕ) : hue x y ≠ hue (x+1) y := by
  intro same
  have := congrArg Fin.val same
  simp only [hue] at this
  omega

theorem hue_diagonal (x y : ℕ) : hue x (y+1) ≠ hue (x+1) y := by
  intro same
  have := congrArg Fin.val same
  simp only [hue] at this
  omega

variable {length width : ℕ} (C : Colouring length width)

def column (x : ℕ) : Displacement := along (hue x) (C.value x) width
def rail (y n : ℕ) : Displacement := along (fun x => hue x y) (fun x => C.value x y) n

theorem one_step (x : ℕ) (inside : x < length) :
    column C x + delta (hue x width) (hue (x+1) width)
      (C.value x width) (C.value (x+1) width) =
    delta (hue x 0) (hue (x+1) 0) (C.value x 0) (C.value (x+1) 0) +
      column C (x+1) := by
  apply columns
  intro y hy
  exact cell _ _ _ _ _ _ _ _
    (hue_vertical x y) (hue_diagonal x y) (hue_horizontal x y).symm
    (hue_horizontal x (y+1)) (hue_vertical (x+1) y).symm
    (C.vertical x (by omega) y hy) (C.diagonal x inside y hy)
    (C.horizontal x inside y (by omega)).symm
    (C.horizontal x inside (y+1) (by omega)) (C.vertical (x+1) (by omega) y hy).symm

/-- Summation over any number of columns keeps the exact signed data on
both ends and both rails. -/
theorem rectangle (n : ℕ) (inside : n ≤ length) :
    column C 0 + rail C width n = rail C 0 n + column C n := by
  induction n with
  | zero => simp [rail,along]
  | succ n ih =>
    have previous := ih (by omega)
    have step := one_step C n (by omega)
    simp only [rail,along,Finset.sum_range_succ] at previous ⊢
    linear_combination previous + step

end FourColor.TriangularStripFlux
