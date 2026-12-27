import Mettapedia.Combinatorics.WitnessRigidity.IntegerThreeKernel

/-!
# All diagonal and antisymmetric products use the same dependency
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.IntegerThree
open Finset Matrix
open scoped Classical

variable {T : Type*} [Fintype T] {d : ℤ} {X Y Z : Rows T}

def cell (Y Z : Rows T) (j k : F) (r : T) := Y j r * Z k r

def skew (Y Z : Rows T) (j k : F) (r : T) := cell Y Z j k r - cell Y Z k j r

theorem diagonal_null (h : Represents d X Y Z) (j : F) : Null X (cell Y Z j j) := by
  intro i
  rw [show (∑ r, X i r * cell Y Z j j r) = entry d i j j from h i j j]
  simp [entry]

theorem skew_null (h : Represents d X Y Z) (j k : F) : Null X (skew Y Z j k) := by
  intro i
  simp only [skew,cell,mul_sub,sum_sub_distrib,h i]
  have e : (i ≠ j ∧ i ≠ k ∧ j ≠ k) ↔ (i ≠ k ∧ i ≠ j ∧ k ≠ j) := by
    exact ⟨fun ⟨a,b,c⟩ => ⟨b,a,c.symm⟩,fun ⟨a,b,c⟩ => ⟨b,a,c.symm⟩⟩
  simp [entry,e]

theorem vanishes (h : Represents d X Y Z) (l : Line X)
    {w : T → ℤ} (hw : Null X w) {r s : T} (hr : w r ≠ 0) (hs : w s = 0)
    (j k : F) : cell Y Z j k s = 0 := by
  have vanish (v : T → ℤ) (hv : Null X v) : v s = 0 := by
    have e := l w v hw hv r s
    rw [hs,zero_mul] at e
    exact (mul_eq_zero.mp e).resolve_left hr
  have a := vanish _ (diagonal_null h j)
  have b := vanish _ (diagonal_null h k)
  have c := sub_eq_zero.mp (show cell Y Z j k s - cell Y Z k j s = 0 from
    vanish _ (skew_null h j k))
  have g : cell Y Z j k s ^ 2 = 0 := by
    rw [sq,show cell Y Z j k s * cell Y Z j k s =
      cell Y Z j k s * cell Y Z k j s from congrArg (cell Y Z j k s * ·) c]
    calc
      _ = cell Y Z j j s * cell Y Z k k s := by unfold cell; ring
      _ = 0 := by rw [a,b,mul_zero]
  exact sq_eq_zero_iff.mp g

omit [Fintype T] in
theorem det_row (p q u i : F) (s : T) :
    skew Y Z p q s * cell Y Z u i s =
      skew Y Z u q s * cell Y Z p i s + skew Y Z p u s * cell Y Z q i s := by
  unfold skew cell
  ring

end Mettapedia.Combinatorics.WitnessRigidity.IntegerThree
