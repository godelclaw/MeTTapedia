import Mettapedia.Combinatorics.WitnessRigidity.BalancedCoverMerge
import Mettapedia.Combinatorics.WitnessRigidity.CubePriceShift

/-!
# Slicing a balanced partition at a prescribed zero
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.BalancedCover
open Finset IntervalBoxes CubePrice
open scoped Classical

variable {U B : Type*} [Fintype U] [DecidableEq U] [Fintype B]

abbrev Survives (C : B → Cube (Option U)) := {i // accepts (C i none) false}

def slice (C : B → Cube (Option U)) (j : Survives C) : Cube U := C j.val ∘ some

def pad (x : U → Bool) : Option U → Bool
  | none => false
  | some i => x i

omit [Fintype U] [DecidableEq U] [Fintype B] in
theorem sliced {C : B → Cube (Option U)} (h : DisjointCover any C) :
    DisjointCover any (slice C) := by
  have up (x : U → Bool) (j : Survives C) (a : fits (slice C j) x) :
      fits (C j.val) (pad x) := by
    rintro (_|i)
    · exact j.property
    exact a i
  constructor
  · intro x
    constructor
    · rintro ⟨i,hi⟩
      obtain ⟨j,hj⟩ := (h.1 (pad x)).mp ⟨some i,hi⟩
      exact ⟨⟨j,hj none⟩,fun u => hj (some u)⟩
    rintro ⟨j,hj⟩
    obtain ⟨(_|i),a⟩ := (h.1 _).mpr ⟨j.val,up x j hj⟩
    · simp [pad] at a
    exact ⟨i,a⟩
  intro x i j a b
  exact Subtype.ext (h.2 _ _ _ (up x i a) (up x j b))

omit [DecidableEq U] [Fintype B] in
theorem good_slice {C : B → Cube (Option U)} (g : ∀ i, Balanced (C i)) (j : Survives C) :
    Sharp 1 (slice C j) := by
  have a := (balanced_iff _).mp (g j.val)
  have e : grade (C j.val none) + gap (slice C j) = 0 := by
    rw [gap,Fintype.sum_option] at a
    exact a
  rw [gap_eq] at e
  unfold Sharp
  rcases j.property with h|h <;> simp [grade,h] at e <;> omega

theorem even {n s : ℕ} (size : Fintype.card U = 2*n)
    (pos : 2 ≤ s) :
    ∃ d : ℕ, (s:ℤ) * d = integral s 1 (any (U := U)) ∧
      IsLeast {q | BlockLift.Weighted (any (U := U)) s q} d := by
  obtain ⟨a,b,h⟩ := selectors (U := Option U) (n := n) (by simp [size])
  have e := sliced (merged h)
  have t := good_slice (C := fun j : Kept a b => j.val) (fun j => j.property.1)
  exact ⟨_,by rw [exact_value s e t,pow_one],shifted pos e t⟩

end Mettapedia.Combinatorics.WitnessRigidity.BalancedCover
