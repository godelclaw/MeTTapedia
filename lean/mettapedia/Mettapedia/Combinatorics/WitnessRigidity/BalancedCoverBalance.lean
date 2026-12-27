import Mettapedia.Combinatorics.WitnessRigidity.CubePriceOptimal

/-!
# The balance of a Boolean interval under extension and reindexing
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.BalancedCover
open Finset IntervalBoxes CubePrice
open scoped Classical

variable {U V : Type*} [Fintype U] [Fintype V]

abbrev Select (U : Type*) := (U → Bool) → Cube U

/-- Giving the cube that contains each string avoids an explicit list of labels. -/
structure Selector (A : Select U) : Prop where
  inside : ∀ x, fits (A x) x
  stable : ∀ x y, fits (A x) y → A y = A x

def grade (a : Option Bool) : ℤ :=
  (if a = none then 1 else 0) - (if a = some false then 1 else 0)

def gap (c : Cube U) : ℤ := ∑ i, grade (c i)

theorem gap_eq (c : Cube U) : gap c = (free c : ℤ) - zeros c := by
  simp [gap,grade,free,zeros,sum_sub_distrib]

theorem balanced_iff (c : Cube U) : Balanced c ↔ gap c = 0 := by
  rw [gap_eq,Balanced]
  omega

/-- Exactly one selector gives a balanced cube for a nonzero word. -/
structure Pair (A B : Select U) : Prop where
  first : Selector A
  second : Selector B
  high : ∀ x, gap (A x) = 0 ∨ gap (A x) = 1
  low : ∀ x, gap (B x) = 0 ∨ gap (B x) = -1
  covers : ∀ x, any x ↔ gap (A x) = 0 ∨ gap (B x) = 0
  unique : ∀ x, gap (A x) = 0 → gap (B x) ≠ 0

def extend (c : Cube U) (a b : Option Bool) : Cube (U ⊕ Bool) :=
  Sum.elim c (fun v => if v then b else a)

theorem gap_extend (c : Cube U) (a b : Option Bool) :
    gap (extend c a b) = gap c + (grade b + grade a) := by
  simp [gap,extend,Fintype.sum_sum_type]

omit [Fintype U] in
theorem fits_extend (c : Cube U) (a b : Option Bool) (x : U ⊕ Bool → Bool) :
    fits (extend c a b) x ↔ fits c (x ∘ Sum.inl) ∧
      accepts a (x (.inr false)) ∧ accepts b (x (.inr true)) := by
  constructor
  · intro h
    exact ⟨fun i => h (.inl i),h (.inr false),h (.inr true)⟩
  rintro ⟨u,v,w⟩ (i|b)
  · exact u i
  cases b
  · exact v
  exact w

end Mettapedia.Combinatorics.WitnessRigidity.BalancedCover
