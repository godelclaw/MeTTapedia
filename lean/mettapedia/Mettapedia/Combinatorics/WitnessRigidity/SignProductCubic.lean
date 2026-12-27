import Mettapedia.Combinatorics.WitnessRigidity.CubicConeCubic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.LinearAlgebra.Matrix.Notation

/-!
# Six coordinates for the permutation products of a three by three matrix
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.SignProduct
open Finset CubicCone
open scoped Classical

variable {I : Type*} [Fintype I]

abbrev Block := Matrix (Fin 3) (Fin 3) ℚ
abbrev Word := Fin 6 → ℚ
abbrev Perm := Equiv.Perm (Fin 3)

/-- Permutation order 123, 231, 312, 132, 213, 321. -/
def letter (A : Block) : Word :=
  ![A 0 0 * A 1 1 * A 2 2, A 0 1 * A 1 2 * A 2 0, A 0 2 * A 1 0 * A 2 1,
    A 0 0 * A 1 2 * A 2 1, A 0 1 * A 1 0 * A 2 2, A 0 2 * A 1 1 * A 2 0]

def sign : Word := ![1,1,1,-1,-1,-1]

def F (v : Word) : ℚ := v 0 * v 1 * v 2 - v 3 * v 4 * v 5

theorem vanishes (A : Block) : F (letter A) = 0 := by
  change (A 0 0 * A 1 1 * A 2 2) * (A 0 1 * A 1 2 * A 2 0) * (A 0 2 * A 1 0 * A 2 1) -
    (A 0 0 * A 1 2 * A 2 1) * (A 0 1 * A 1 0 * A 2 2) * (A 0 2 * A 1 1 * A 2 0) = 0
  ring

theorem homogeneous (r : ℚ) (v : Word) : F (r • v) = r^3 * F v := by
  simp only [F,Pi.smul_apply,smul_eq_mul]
  ring

theorem restriction (v : Word) :
    ∃ a b c, ∀ r : ℚ, F (v + r • sign) = a + r * (b + r * (c + r * F sign)) := by
  refine ⟨F v,v 0*v 1 + v 1*v 2 + v 2*v 0 + v 3*v 4 + v 4*v 5 + v 5*v 3,
    v 0 + v 1 + v 2 - v 3 - v 4 - v 5,?_⟩
  intro r
  simp [F,sign]
  ring

def cone : Cone Word :=
  cubic sign (LinearMap.proj 0) rfl F (by
    change (1:ℚ)*1*1 - (-1)*(-1)*(-1) ≠ 0
    norm_num) homogeneous restriction

theorem allowed (A : Block) (ne : letter A ≠ 0) : cone.allowed (letter A) :=
  ⟨vanishes A,ne⟩

end Mettapedia.Combinatorics.WitnessRigidity.SignProduct
