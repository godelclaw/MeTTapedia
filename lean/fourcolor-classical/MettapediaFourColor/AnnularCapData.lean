import MettapediaFourColor.GraphRotationRows
import MettapediaFourColor.ListRotationTransport
import MettapediaFourColor.FiniteStarRotation

/-!
# A geometric interface for interchangeable annular caps

A cap records all internal incidences, its attachments to a sixteen-vertex
row, and both orientations of its complete cyclic stars. Certification
checks local triangular faces, a descending tree and the cap Euler budget.
There is no colouring, reduction history or assumed global planar graph.
-/

namespace FourColor.AnnularCapData

open SimpleGraph

abbrev Column := Fin 16

structure Raw where
  size : ℕ
  graph : SimpleGraph (Fin size)
  adjacencyDecidable : DecidableRel graph.Adj
  attach : Bool → Fin size → Column → Prop
  attachDecidable : ∀ side, DecidableRel (attach side)
  template : Bool → Fin size → List (Fin size ⊕ Column)
  boundary : Bool → Column → Fin size × Fin size
  gate : Fin size
  parent : Fin size → Fin size
  rank : Fin size → ℕ

attribute [instance] Raw.adjacencyDecidable Raw.attachDecidable

instance (T : Raw) : NeZero T.size := ⟨by have h := T.gate.isLt; omega⟩

abbrev HalfVertex (T : Raw) := Fin T.size ⊕ Column

def halfAdmitted (T : Raw) (side : Bool) : HalfVertex T → HalfVertex T → Prop
  | .inl u,.inl v => T.graph.Adj u v
  | .inl u,.inr c => T.attach side u c
  | .inr c,.inl u => T.attach side u c
  | .inr c,.inr d => d = c + if side then 1 else 15

instance (T : Raw) (side : Bool) : DecidableRel (halfAdmitted T side) := by
  rintro (u | c) (v | d) <;> dsimp only [halfAdmitted] <;> infer_instance

def halfNext (T : Raw) (side : Bool) : HalfVertex T → HalfVertex T → HalfVertex T
  | .inl u,v => (T.template side u).formPerm v
  | .inr c,.inl u => if u = (T.boundary side c).1
      then .inl (T.boundary side c).2 else .inr (c + if side then 1 else 15)
  | .inr c,.inr _ => .inl (T.boundary side c).1

def halfFace (T : Raw) (side : Bool) (e : HalfVertex T × HalfVertex T) :
    HalfVertex T × HalfVertex T := (e.2,halfNext T side e.2 e.1)

structure Certified extends Raw where
  templateNodup : ∀ side v, (template side v).Nodup
  templateCaps : ∀ side u v, .inl v ∈ template side u ↔ graph.Adj u v
  templateRow : ∀ side u c, .inr c ∈ template side u ↔ attach side u c
  boundaryDistinct : ∀ side c, (boundary side c).1 ≠ (boundary side c).2
  boundaryAdjacent : ∀ side u c,
    (u = (boundary side c).1 ∨ u = (boundary side c).2) ↔ attach side u c
  halfClosed : ∀ side u v, halfAdmitted toRaw side u v →
    halfAdmitted toRaw side (halfFace toRaw side (u,v)).1 (halfFace toRaw side (u,v)).2
  halfTriangles : ∀ side u v, halfAdmitted toRaw side u v →
    halfFace toRaw side (halfFace toRaw side (halfFace toRaw side (u,v))) = (u,v)
  tree : ∀ v, v ≠ gate → graph.Adj v (parent v) ∧ rank (parent v) < rank v
  gateAttached : ∀ side, attach side gate 0
  lengthBalance : ∀ side, (∑ v, (template side v).length) + 6 = 6 * size

instance (T : Certified) : NeZero T.size := inferInstanceAs (NeZero T.toRaw.size)

end FourColor.AnnularCapData
