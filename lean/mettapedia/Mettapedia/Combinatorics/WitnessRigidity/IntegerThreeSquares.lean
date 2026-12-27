import Mettapedia.Combinatorics.WitnessRigidity.IntegerThreeSymmetry

/-!
# Products in any active term have fixed absolute ratios
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.IntegerThree
open Finset Matrix
open scoped Classical

variable {T : Type*} [Fintype T] {d : ℤ} {X Y Z : Rows T}

theorem squares (h : Represents d X Y Z) (l : Line X) (nz : d ≠ 0)
    (i j : F) (s : T) : cell Y Z i j s ^ 2 = cell Y Z i i s * cell Y Z j j s := by
  calc
    _ = cell Y Z i j s * cell Y Z j i s := by rw [← symmetric h l nz i j,sq]
    _ = _ := by unfold cell; ring

theorem ratios (h : Represents d X Y Z) (l : Line X) (nz : d ≠ 0)
    (i j p q : F) (r s : T) :
    (cell Y Z i j r * cell Y Z p q s)^2 =
      (cell Y Z p q r * cell Y Z i j s)^2 := by
  rw [mul_pow,mul_pow,squares h l nz,squares h l nz,squares h l nz,squares h l nz]
  have slide (u v : F) : cell Y Z u u r * cell Y Z v v s =
      cell Y Z v v r * cell Y Z u u s :=
    (l _ _ (diagonal_null h u) (diagonal_null h v) r s).trans (mul_comm ..)
  rw [mul_mul_mul_comm,slide i p,slide j q,mul_mul_mul_comm]

theorem present (h : Represents d X Y Z) (nz : d ≠ 0) (i : F) :
    ∃ r j, cell Y Z i j r ≠ 0 := by
  obtain ⟨p,j,ok⟩ := (show ∀ i : F, ∃ p j : F, p ≠ i ∧ p ≠ j ∧ i ≠ j by decide) i
  have a : ∑ r, X p r * (Y i r * Z j r) ≠ 0 := by
    rw [h p,entry,ite_eq_left ok]
    exact nz
  obtain ⟨r,_,e⟩ := exists_ne_zero_of_sum_ne_zero a
  exact ⟨r,j,right_ne_zero_of_mul e⟩

theorem anchor (h : Represents d X Y Z) (l : Line X) (nz : d ≠ 0) :
    ∃ s, ∀ i j, cell Y Z i j s ≠ 0 := by
  obtain ⟨s,j,a⟩ := present h nz 0
  have active (i : F) : cell Y Z i i s ≠ 0 := by
    obtain ⟨r,v,e⟩ := present h nz i
    have ne := pow_ne_zero 2 (mul_ne_zero e a)
    rw [ratios h l nz,mul_pow,squares h l nz i v s] at ne
    exact left_ne_zero_of_mul (right_ne_zero_of_mul ne)
  refine ⟨s,fun u v => ?_⟩
  have q := mul_ne_zero (active u) (active v)
  rw [← squares h l nz] at q
  exact fun z => q (by rw [z]; norm_num)

end Mettapedia.Combinatorics.WitnessRigidity.IntegerThree
