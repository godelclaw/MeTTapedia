import Mettapedia.Combinatorics.WitnessRigidity.CycleVolumeObservation

/-!
# Walk counts on three colours with fixed endpoints
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.CycleVolume
open Finset DynamicCover Profile MenuForce ForestCut DistinctGraph
open scoped Classical

variable {V : Type*} {s t : Finset V} {u v w : V} {p q l : List V}
variable {O : Colour → Colour → Prop} {a b : Colour} {E : V → V → Prop}

def counts : ℕ → ℕ × ℕ
  | 0 => (0,1)
  | n+1 => (2 * (counts n).2,(counts n).1 + (counts n).2)

def ways (n : ℕ) (a b : Colour) :=
  if a = b then (counts n).1 else (counts n).2

theorem ways_step (n : ℕ) (a b : Colour) :
    ways (n+1) a b = ways n (shade a true) b + ways n (shade a false) b := by
  by_cases eq : a = b
  · subst b
    have ne (i) := (shade_range a (shade a i)).mpr ⟨i,rfl⟩
    simp [ways,counts,ne,two_mul]
  obtain ⟨i,rfl⟩ := (shade_range a b).mp (Ne.symm eq)
  cases i <;> simp [ways,counts,eq,(shade_inj a).eq_iff,add_comm]

theorem state (n : ℕ) :
    (counts n).1 + 2 * (counts n).2 = 2^(n+1) ∧
    ((n % 2 = 1 ∧ (counts n).1 = (counts n).2 + 1) ∨
     (n % 2 = 0 ∧ (counts n).2 = (counts n).1 + 1)) := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [pow_succ]
    simp only [counts]
    omega

theorem returns {n : ℕ} (even : (n+1) % 2 = 0) :
    3 * (counts n).1 = 2^(n+1) + 2 := by
  have := state n
  omega

end Mettapedia.Combinatorics.WitnessRigidity.CycleVolume
