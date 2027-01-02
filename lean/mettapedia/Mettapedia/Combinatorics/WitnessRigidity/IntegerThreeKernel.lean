import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Fin.VecNotation

/-!
# Four summands leave only one dependency in each flattening
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.IntegerThree
open Finset Matrix
open scoped Classical

variable {T : Type*} [Fintype T]

abbrev F := Fin 3
abbrev Rows (T : Type*) := F → T → ℤ

def entry (d : ℤ) (i j k : F) : ℤ := if i ≠ j ∧ i ≠ k ∧ j ≠ k then d else 0

def Represents (d : ℤ) (X Y Z : Rows T) :=
  ∀ i j k, ∑ r, X i r * (Y j r * Z k r) = entry d i j k

def Null (X : Rows T) (v : T → ℤ) := ∀ i, ∑ r, X i r * v r = 0

def Line (X : Rows T) := ∀ u v, Null X u → Null X v →
  ∀ r s, u r * v s = u s * v r

def mat (X : Rows T) : Matrix F T ℚ := Matrix.of fun i r => (X i r : ℚ)

variable {d : ℤ} {X Y Z : Rows T}

theorem flatten (h : Represents d X Y Z) (nz : d ≠ 0) : 3 ≤ (mat X).rank := by
  let R : Matrix T F ℚ := Matrix.of fun r j => (↑(Y (j+1) r * Z (j+2) r) : ℚ)
  have e : mat X * R = diagonal (fun _ => (d : ℚ)) := by
    ext i j
    have same : ∀ i j : F, (i ≠ j+1 ∧ i ≠ j+2 ∧ j+1 ≠ j+2) ↔ i = j := by decide
    simp only [Matrix.mul_apply,mat,R,of_apply,← Int.cast_mul,← Int.cast_sum,h i,entry,same,
      diagonal_apply,Int.cast_ite,Int.cast_zero]
  have a := rank_mul_le_left (mat X) R
  rw [e,rank_diagonal] at a
  simpa [nz,F] using a

theorem in_kernel {v : T → ℤ} (h : Null X v) :
    (fun r => (v r : ℚ)) ∈ LinearMap.ker (mat X).mulVecLin := by
  rw [LinearMap.mem_ker,mulVecLin_apply]
  funext i
  simp only [mulVec,mat,dotProduct,of_apply,← Int.cast_mul,← Int.cast_sum,h i,
    Int.cast_zero,Pi.zero_apply]

theorem line (h : Represents d X Y Z) (nz : d ≠ 0) (size : Fintype.card T ≤ 4) :
    Line X := by
  have a := flatten h nz
  have e := (mat X).mulVecLin.finrank_range_add_finrank_ker
  rw [Module.finrank_pi] at e
  unfold Matrix.rank at a
  have b : Module.finrank ℚ (LinearMap.ker (mat X).mulVecLin) ≤ 1 := by omega
  obtain ⟨w,hw⟩ := finrank_le_one_iff.mp b
  intro u v hu hv r s
  obtain ⟨p,hp⟩ := hw ⟨_,in_kernel hu⟩
  obtain ⟨q,hq⟩ := hw ⟨_,in_kernel hv⟩
  have x (t : T) : p * w.val t = (u t : ℚ) := congrArg (fun z => z.val t) hp
  have y (t : T) : q * w.val t = (v t : ℚ) := congrArg (fun z => z.val t) hq
  have d : (u r : ℚ) * v s = u s * (v r : ℚ) := by
    rw [← x,← x,← y,← y]
    ring
  exact_mod_cast d

end Mettapedia.Combinatorics.WitnessRigidity.IntegerThree
