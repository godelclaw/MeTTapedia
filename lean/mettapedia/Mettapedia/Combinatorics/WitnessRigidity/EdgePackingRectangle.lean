import Mettapedia.Combinatorics.WitnessRigidity.EdgePackingSign

/-!
# Packing a two by three rectangle in either orientation
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.EdgePacking
open Matrix Finset

open Equiv
variable {K I L V : Type*} [Field K]
variable (P : Layout I L V) (X : V → V → K)

def endpoint (i : Tri) (b : Bool) : Tri := if b then next i else i

/-- Vary the column pair or the row pair in a rectangle. The other
side stays fixed. The slots may use different orientations. -/
def Layout.Rect (i : I) := ∃ (pair : Bool → V) (triple : Tri → V),
  (∀ j b, P.src j (.inl (i,b)) = pair b ∧
          P.dst j (.inl (i,b)) = triple (endpoint (j i) b)) ∨
  (∀ j b, P.src j (.inl (i,b)) = triple (endpoint (j i) b) ∧
          P.dst j (.inl (i,b)) = pair b)

def Layout.localCost (i : I) (j : I → Tri) (b : Bool) :=
  ∏ a, X (P.src j (.inl (i,a))) (P.dst j (.inl (i,flip b a)))

/-- Write a local price as the product of a factor on the row block
and one on the column block. -/
theorem rectangle (h : ∀ a b, X a b ≠ 0) (i : I) (shape : P.Rect i) :
    ∃ a b : Tri → K, (∀ z, a z ≠ 0) ∧ (∀ z, b z ≠ 0) ∧
      ∀ j (t : Bool), P.localCost X i j t =
        a (j i) * b (if t then next (j i) else j i) := by
  obtain ⟨r,c,form⟩ := shape
  rcases form with reg | tr
  · let f := fun y z => X (r y) (c z)
    refine ⟨fun z => f true z * f true (next z),fun z => f false z / f true z,
      fun z => mul_ne_zero (h _ _) (h _ _),fun z => div_ne_zero (h _ _) (h _ _),?_⟩
    intro j t
    cases t <;> simp [Layout.localCost,flip,fun j b => (reg j b).1,
      fun j b => (reg j b).2,endpoint,f]
    · field_simp [h]
    · field_simp [h]
  let f := fun y z => X (c z) (r y)
  refine ⟨fun z => f true z * f true (next z),fun z => f false z / f true z,
    fun z => mul_ne_zero (h _ _) (h _ _),fun z => div_ne_zero (h _ _) (h _ _),?_⟩
  intro j t
  cases t <;> simp [Layout.localCost,flip,fun j b => (tr j b).1,
    fun j b => (tr j b).2,endpoint,f]
  · field_simp [h]
  · field_simp [h]

end Mettapedia.Combinatorics.WitnessRigidity.EdgePacking
