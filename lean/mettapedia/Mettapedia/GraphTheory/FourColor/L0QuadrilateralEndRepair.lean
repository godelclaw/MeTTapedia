import Mettapedia.GraphTheory.FourColor.L0WiredEvenEndRepair

/-! # Repair at an alternating quadrilateral end

The eleven-vertex piece has three pentagonal faces in a chain. Its seven
ordered ports retain the four middle L₀ ports and the three outside edges
at the remaining corners of the quadrilateral in the smaller map.

This is the length-four instance of the uniform alternating-end repair.
Its exact incidence isomorphism transports complete colouring witnesses.
Other words of the seven-vertex smaller piece lie outside this contract.
Recognition of the square in an ambient minimal counterexample is separate.
-/

namespace Mettapedia.GraphTheory.FourColor.L0QuadrilateralEndRepair

open Color
open scoped Matrix
open GoertzelV24PortTangleGluing GoertzelV24PortTangleGluing.PortTangle
open GoertzelV24PortTangleCommonKempeWeb GoertzelV24PortTangleCutParity
open GoertzelV24PortTanglePhysicalKempeClosure GoertzelV24HexagonPairingTargetAwareBoundary
open PortTangleKempeHistory

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false

abbrev Word := Fin 7 → Color
abbrev Interior := Fin 13 × Bool
abbrev D := Interior ⊕ Fin 7

def start : Fin 13 → Fin 11 := ![0,1,2,3,4,5,6,7,1,0,7,8,9]
def finish : Fin 13 → Fin 11 := ![1,2,3,4,5,6,7,0,5,8,10,9,10]

def vertex : D → Fin 11
  | .inl (e,b) => if b then finish e else start e
  | .inr p => ![2,3,4,6,10,9,8] p

def piece : PortTangle (Fin 11) Interior (Fin 7) where
  vert := vertex
  alpha := fun (e,b) => (e,!b)
  alpha_involutive := by rintro ⟨e,b⟩;cases b <;> rfl
  alpha_fixfree := by rintro ⟨e,b⟩;cases b <;> simp
  no_self_loops := by decide +kernel

/-- The complete cubic stars in their planar cyclic order. -/
def star : Fin 11 × Fin 3 → D :=
  fun s => ![
    ![.inl (9,false),.inl (0,false),.inl (7,true)],
    ![.inl (0,true),.inl (1,false),.inl (8,false)],
    ![.inl (1,true),.inr 0,.inl (2,false)],
    ![.inl (2,true),.inr 1,.inl (3,false)],
    ![.inl (3,true),.inr 2,.inl (4,false)],
    ![.inl (4,true),.inl (5,false),.inl (8,true)],
    ![.inl (5,true),.inr 3,.inl (6,false)],
    ![.inl (6,true),.inl (10,false),.inl (7,false)],
    ![.inl (9,true),.inl (11,false),.inr 6],
    ![.inl (11,true),.inl (12,false),.inr 5],
    ![.inl (12,true),.inl (10,true),.inr 4]] s.1 s.2

def slot : D → Fin 11 × Fin 3
  | .inl (e,false) =>
      ![(0,1),(1,1),(2,2),(3,2),(4,2),(5,1),(6,2),(7,2),
        (1,2),(0,0),(7,1),(8,1),(9,1)] e
  | .inl (e,true) =>
      ![(1,0),(2,0),(3,0),(4,0),(5,0),(6,0),(7,0),(0,2),
        (5,2),(8,0),(10,1),(9,0),(10,0)] e
  | .inr p => ![(2,1),(3,1),(4,1),(6,1),(10,2),(9,2),(8,2)] p

def coordinates : D ≃ Fin 11 × Fin 3 where
  toFun := slot
  invFun := star
  left_inv := by decide +kernel
  right_inv := by decide +kernel

theorem coordinates_vertex : ∀ d, piece.vert d = (coordinates d).1 := by
  decide +kernel

def read (w : Word) (x : Fin 13 → Color) : D → Color :=
  Sum.elim (fun d => x d.1) w

def field (w : Word) (x : Fin 13 → Color) : Coloring piece where
  color := read w x
  invariant := fun _ => rfl

def Extension (w : Word) (x : Fin 13 → Color) : Prop :=
  ∀ v : Fin 11, ProperColorTriple
    (read w x (star (v,0))) (read w x (star (v,1))) (read w x (star (v,2)))
  deriving Decidable

theorem field_proper_iff (w : Word) (x : Fin 13 → Color) :
    IsProper (field w x) ↔ Extension w x := by
  rw [FullereneL0ColourContract.proper_iff_vertex_triples
    piece coordinates coordinates_vertex]
  rfl

def squareWord : Word := ![purple,purple,blue,red,purple,purple,purple]

abbrev JoinedInterior :=
  ((FullereneL0ColourContract.NewI ⊕ CubicPathTangle.Interior 2) ⊕ (Fin 2 ⊕ Fin 2))

def vertexCoordinates : (Fin 8 ⊕ Fin 3) ≃ Fin 11 where
  toFun
    | .inl v => ⟨v.val,by have := v.isLt; omega⟩
    | .inr v => ⟨8+v.val,by have := v.isLt; omega⟩
  invFun v := if h : v.val<8 then .inl ⟨v.val,h⟩
    else .inr ⟨v.val-8,by have := v.isLt; omega⟩
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def interiorCoordinates : JoinedInterior ≃ Interior where
  toFun
    | .inl (.inl (e,b)) => (⟨e.val,by have := e.isLt; omega⟩,b)
    | .inl (.inr (e,b)) => (⟨11+e.val,by have := e.isLt; omega⟩,b)
    | .inr (.inl p) => (if p=0 then 9 else 10,false)
    | .inr (.inr p) => (if p=0 then 9 else 10,true)
  invFun d := if h : d.1.val<9 then .inl (.inl (⟨d.1.val,h⟩,d.2))
    else if d.1=9 then .inr (if d.2 then .inr 0 else .inl 0)
    else if d.1=10 then .inr (if d.2 then .inr 1 else .inl 1)
    else .inl (.inr (⟨d.1.val-11,by have := d.1.isLt; omega⟩,d.2))
  left_inv := by decide +kernel
  right_inv := by decide +kernel

/-- The shared family theorem's length-four member is this complete
literal eleven-vertex graph with these same seven labelled ports. -/
def familyIso : PortTangleKempeIsomorphism.Iso (L0EvenEndRepair.piece 1) piece where
  vertex := vertexCoordinates
  interior := interiorCoordinates
  boundary := Equiv.refl _
  alpha := by decide +kernel
  vert := by decide +kernel

noncomputable section
variable {V I : Type} [Fintype V] [Fintype I] [DecidableEq V] [DecidableEq I]
  (T : PortTangle V I (Fin 7))

theorem physical_repair (cubic : IsCubic T) (c : Coloring T) (proper : IsProper c)
    (shape : word c = squareWord)
    (noncrossing : Compositional.CyclicBoundaryMatching.IsNoncrossingMatching
      (physicalMate T cubic c proper .redPurple)) :
    ∃ d : Coloring T, History T c d ∧ IsProper d ∧ Nonempty (Col piece (word d)) := by
  have same : squareWord=L0EvenEndRepair.initialWord 1 := by decide +kernel
  obtain ⟨d,history,hd,⟨x⟩⟩ := L0WiredEvenEndRepair.unwired_repair 1 T cubic c proper
    (shape.trans same) noncrossing
  exact ⟨d,history,hd,⟨⟨familyIso.map x.val,familyIso.proper _ x.property.1,x.property.2⟩⟩⟩

end
end Mettapedia.GraphTheory.FourColor.L0QuadrilateralEndRepair
