import Mettapedia.Combinatorics.WitnessRigidity.CubePriceBound

/-!
# Splitting a cube at a free coordinate preserves signed mass
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.CubePrice
open Finset IntervalBoxes
open scoped Classical

variable {U B : Type*} [Fintype U] [DecidableEq U] [Fintype B]

abbrev Cube (U : Type*) := U → Option Bool

def zeros (c : Cube U) := (univ.filter fun u => c u = some false).card
def free (c : Cube U) := (univ.filter fun u => c u = none).card
def fixed (x : U → Bool) : Cube U := fun u => some (x u)
def measure (k : ℤ) (a : ℕ) (c : Cube U) := value k (zeros c + a) (free c)
def force (c : Cube U) (u : U) (b : Bool) : Cube U := Function.update c u (some b)

variable {c : Cube U} {u : U}

theorem free_force (h : c u = none) (b : Bool) : free (force c u b) + 1 = free c := by
  let s := univ.filter fun i => c i = none
  have e : (univ.filter fun i => force c u b i = none) = s.erase u := by
    ext i
    rw [mem_filter]
    by_cases g : i = u
    · simp [g,force]
    simp [force,s,g]
  rw [free,e]
  exact card_erase_add_one (mem_filter.mpr ⟨mem_univ _,h⟩)

theorem zeros_true (h : c u = none) : zeros (force c u true) = zeros c := by
  unfold zeros
  congr 1
  ext i
  rw [mem_filter]
  by_cases g : i = u
  · simp [g,force,h]
  simp [force,g]

theorem zeros_false (h : c u = none) : zeros (force c u false) = zeros c + 1 := by
  have e : (univ.filter fun i => force c u false i = some false) =
      insert u (univ.filter fun i => c i = some false) := by
    ext i
    rw [mem_filter]
    by_cases g : i = u
    · simp [g,force]
    simp [force,g]
  rw [zeros,e,card_insert_of_notMem (by simp [h])]
  rfl

theorem additive (k : ℤ) (a : ℕ) (h : c u = none) :
    measure k a c = measure k a (force c u true) + measure k a (force c u false) := by
  have e := free_force h true
  have f := free_force h false
  simp only [measure,zeros_true h,zeros_false h]
  rw [show free (force c u false) = free (force c u true) by omega,← e,step,Nat.succ_add]

omit [Fintype U] in
theorem fits_force (h : c u = none) (b : Bool) (x : U → Bool) :
    fits (force c u b) x ↔ fits c x ∧ x u = b := by
  constructor
  · intro a
    refine ⟨fun i => ?_,?_⟩
    · by_cases e : i = u
      · exact .inl (e ▸ h)
      simpa [force,e] using a i
    simpa [force,accepts,eq_comm] using a u
  rintro ⟨a,e⟩ i
  by_cases g : i = u
  · simp [force,g,e,accepts]
  simpa [force,g] using a i

end Mettapedia.Combinatorics.WitnessRigidity.CubePrice
