import Mettapedia.Combinatorics.WitnessRigidity.IntegerThreeScale

/-!
# Exact integer term count for the scaled permanent of order three
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.IntegerThree
open Finset Matrix
open scoped Classical

variable {T : Type*} [Fintype T] {d : ℤ} {X Y Z : Rows T}

theorem four_lower (h : Represents d X Y Z) (nz : d ≠ 0) : 4 ≤ Fintype.card T := by
  by_contra! e
  have a := flatten h nz
  have f := (mat X).mulVecLin.finrank_range_add_finrank_ker
  rw [Module.finrank_pi] at f
  unfold Matrix.rank at a
  have b : Module.finrank ℚ (LinearMap.ker (mat X).mulVecLin) = 0 := by omega
  have mem := in_kernel (diagonal_null h 0)
  rw [Submodule.finrank_eq_zero.mp b,Submodule.mem_bot] at mem
  obtain ⟨s,g⟩ := anchor h (line h nz (by omega)) nz
  exact g 0 0 (by simpa using congrFun mem s)

theorem scale (h : Represents d X Y Z) (a : ℤ) :
    Represents (d*a) (fun i r => X i r * a) Y Z := by
  intro i j k
  calc
    _ = (∑ r, X i r * (Y j r * Z k r)) * a := by
      rw [sum_mul]
      exact sum_congr rfl fun r _ => by ring
    _ = _ := by rw [h]; simp [entry,ite_mul]

def Terms (d : ℤ) (n : ℕ) := ∃ X Y Z : Rows (Fin n), Represents d X Y Z

theorem four_upper (ok : (4:ℤ) ∣ d) : Terms d 4 := by
  let X : Rows (Fin 4) := ![![1,-1,-1,1],![1,-1,1,-1],![1,1,-1,-1]]
  let Y : Rows (Fin 4) := ![![1,1,1,1],![1,1,-1,-1],![1,-1,1,-1]]
  have a : Represents 4 X Y Y := by
    unfold Represents
    decide +kernel
  obtain ⟨m,rfl⟩ := ok
  exact ⟨_,_,_,scale a m⟩

theorem five_upper (d : ℤ) : Terms d 5 := by
  let X : Rows (Fin 5) := ![![1,1,-1,0,0],![1,0,0,1,-1],![-1,0,1,0,1]]
  let Y : Rows (Fin 5) := ![![0,0,0,1,1],![0,1,1,0,0],![1,0,1,0,1]]
  let Z : Rows (Fin 5) := ![![1,1,1,0,0],![1,0,0,1,1],![0,1,0,1,0]]
  have a : Represents 1 X Y Z := by
    unfold Represents
    decide +kernel
  exact ⟨_,_,_,by simpa only [one_mul] using scale a d⟩

theorem exact_count (nz : d ≠ 0) : IsLeast {n | Terms d n} (if (4:ℤ) ∣ d then 4 else 5) := by
  constructor
  · split
    next ok => exact four_upper ok
    next => exact five_upper d
  rintro n ⟨x,y,z,h⟩
  split
  next => simpa using four_lower h nz
  next bad => simpa using lower h bad

end Mettapedia.Combinatorics.WitnessRigidity.IntegerThree
