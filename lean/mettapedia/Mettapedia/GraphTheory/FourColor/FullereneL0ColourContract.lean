import Mettapedia.GraphTheory.FourColor.GoertzelV24PortTangleGluing
import Mettapedia.GraphTheory.FourColor.GoertzelV24Square
import Mettapedia.GraphTheory.FourColor.ZigzagRingTangle
import Mettapedia.GSLT.Core.LooseRelationEquipment
import Mathlib.Data.Fin.VecNotation

/-! # The six-port colouring contract of the L₀ expansion

The L₀ construction replaces a four-vertex zigzag tree by an eight-vertex
cycle with a chord, forming two pentagons. The six ordered incidences are
retained. See Hasheminezhad, Fleischner and McKay (2008), and Brinkmann,
Goedgebeur and McKay, *The Generation of Fullerenes*, arXiv:1207.7010v2,
Figures 1 and 2.

This module concerns actual dart colourings of those two pieces. A joint
six-port condition admits a symbolic reconstruction. A different proper
tree colouring has no extension with the same six port colours, so a
universal identity-boundary GSLT cell does not exist. This obstruction does
not exclude exterior recolouring or geometrically restricted repair.
-/

namespace Mettapedia.GraphTheory.FourColor.FullereneL0ColourContract

open scoped Matrix
open GoertzelV24PortTangleGluing GoertzelV24PortTangleGluing.PortTangle
open Mettapedia.GSLT.LooseRelationEquipment
open Fin.NatCast

abbrev Word := Fin 6 → Color
abbrev OldI := Fin 3 × Bool
abbrev NewI := Fin 9 × Bool
abbrev OldD := OldI ⊕ Fin 6
abbrev NewD := NewI ⊕ Fin 6

def flip {n : Nat} (d : Fin n × Bool) : Fin n × Bool := (d.1,!d.2)

def oldVert : OldD → Fin 4
  | .inl (e,b) => if b then e.succ else e.castSucc
  | .inr p => ![0,2,3,3,1,0] p

def newStart : Fin 9 → Fin 8 := ![0,1,2,3,4,5,6,7,1]
def newEnd : Fin 9 → Fin 8 := ![1,2,3,4,5,6,7,0,5]

def newVert : NewD → Fin 8
  | .inl (e,b) => if b then newEnd e else newStart e
  | .inr p => ![0,2,3,4,6,7] p

def old : PortTangle (Fin 4) OldI (Fin 6) where
  vert := oldVert
  alpha := flip
  alpha_involutive := by rintro ⟨e,b⟩; cases b <;> rfl
  alpha_fixfree := by rintro ⟨e,b⟩; cases b <;> simp [flip]
  no_self_loops := by decide +kernel

def expanded : PortTangle (Fin 8) NewI (Fin 6) where
  vert := newVert
  alpha := flip
  alpha_involutive := by rintro ⟨e,b⟩; cases b <;> rfl
  alpha_fixfree := by rintro ⟨e,b⟩; cases b <;> simp [flip]
  no_self_loops := by decide +kernel

/-- Complete cubic stars, retaining the cyclic order of the zigzag tree. -/
def oldStar (s : Fin 4 × Fin 3) : OldD :=
  ![![.inr 0,.inl (0,false),.inr 5],
    ![.inl (0,true),.inl (1,false),.inr 4],
    ![.inl (1,true),.inr 1,.inl (2,false)],
    ![.inl (2,true),.inr 2,.inr 3]] s.1 s.2

def oldSlot : OldD → Fin 4 × Fin 3
  | .inl (e,false) => ![(0,1),(1,1),(2,2)] e
  | .inl (e,true) => ![(1,0),(2,0),(3,0)] e
  | .inr p => ![(0,0),(2,1),(3,1),(3,2),(1,2),(0,2)] p

def oldCoords : OldD ≃ Fin 4 × Fin 3 where
  toFun := oldSlot
  invFun := oldStar
  left_inv := by decide +kernel
  right_inv := by decide +kernel

/-- The two pentagons share edge eight; edges zero through seven form the rim. -/
def newStar (s : Fin 8 × Fin 3) : NewD :=
  ![![.inl (7,true),.inr 0,.inl (0,false)],
    ![.inl (0,true),.inl (1,false),.inl (8,false)],
    ![.inl (1,true),.inr 1,.inl (2,false)],
    ![.inl (2,true),.inr 2,.inl (3,false)],
    ![.inl (3,true),.inr 3,.inl (4,false)],
    ![.inl (4,true),.inl (5,false),.inl (8,true)],
    ![.inl (5,true),.inr 4,.inl (6,false)],
    ![.inl (6,true),.inr 5,.inl (7,false)]] s.1 s.2

def newSlot : NewD → Fin 8 × Fin 3
  | .inl (e,false) => ![(0,2),(1,1),(2,2),(3,2),(4,2),(5,1),(6,2),(7,2),(1,2)] e
  | .inl (e,true) => ![(1,0),(2,0),(3,0),(4,0),(5,0),(6,0),(7,0),(0,0),(5,2)] e
  | .inr p => ![(0,1),(2,1),(3,1),(4,1),(6,1),(7,1)] p

def newCoords : NewD ≃ Fin 8 × Fin 3 where
  toFun := newSlot
  invFun := newStar
  left_inv := by decide +kernel
  right_inv := by decide +kernel

theorem old_coords_vertex : ∀ d, old.vert d = (oldCoords d).1 := by decide +kernel
theorem new_coords_vertex : ∀ d, expanded.vert d = (newCoords d).1 := by decide +kernel

/-- Properness is exactly properness of the three actual incidences at each vertex. -/
theorem proper_iff_vertex_triples {V I P : Type*} (T : PortTangle V I P)
    (coords : (I ⊕ P) ≃ V × Fin 3) (hv : ∀ d, T.vert d = (coords d).1)
    (c : Coloring T) :
    IsProper c ↔ ∀ v, ProperColorTriple
      (c.color (coords.symm (v,0))) (c.color (coords.symm (v,1)))
      (c.color (coords.symm (v,2))) := by
  constructor
  · intro h v
    have star (s : Fin 3) : T.vert (coords.symm (v,s)) = v := by simp [hv]
    refine ⟨h.1 _,h.1 _,h.1 _,?_,?_,?_⟩
    all_goals
      apply h.2
      · simp [star]
      · apply coords.symm.injective.ne
        intro eq
        have slots := congrArg Prod.snd eq
        have values := congrArg Fin.val slots
        norm_num at values
  · intro h
    constructor
    · intro d
      obtain ⟨⟨v,s⟩,rfl⟩ := coords.symm.surjective d
      have ht := h v
      fin_cases s
      · exact ht.1
      · exact ht.2.1
      · exact ht.2.2.1
    · intro d e heq hne
      obtain ⟨⟨v,s⟩,rfl⟩ := coords.symm.surjective d
      obtain ⟨⟨u,t⟩,rfl⟩ := coords.symm.surjective e
      have vu : v = u := by simpa [hv] using heq
      subst u
      have st : s ≠ t := by
        intro eq
        subst t
        exact hne rfl
      have ht := h v
      fin_cases s <;> fin_cases t
      · exact (st rfl).elim
      · exact ht.2.2.2.1
      · exact ht.2.2.2.2.1
      · exact ht.2.2.2.1.symm
      · exact (st rfl).elim
      · exact ht.2.2.2.2.2
      · exact ht.2.2.2.2.1.symm
      · exact ht.2.2.2.2.2.symm
      · exact (st rfl).elim

def oldField (w : Word) (x : Fin 3 → Color) : Coloring old where
  color := Sum.elim (fun d => x d.1) w
  invariant := fun _ => rfl

def newField (w : Word) (x : Fin 9 → Color) : Coloring expanded where
  color := Sum.elim (fun d => x d.1) w
  invariant := fun _ => rfl

def OldExtension (w : Word) (x : Fin 3 → Color) : Prop :=
  ProperColorTriple (w 0) (x 0) (w 5) ∧
  ProperColorTriple (x 0) (x 1) (w 4) ∧
  ProperColorTriple (x 1) (w 1) (x 2) ∧
  ProperColorTriple (x 2) (w 2) (w 3)
  deriving Decidable

def NewExtension (w : Word) (x : Fin 9 → Color) : Prop :=
  ProperColorTriple (x 7) (w 0) (x 0) ∧
  ProperColorTriple (x 0) (x 8) (x 1) ∧
  ProperColorTriple (x 1) (w 1) (x 2) ∧
  ProperColorTriple (x 2) (w 2) (x 3) ∧
  ProperColorTriple (x 3) (w 3) (x 4) ∧
  ProperColorTriple (x 4) (x 8) (x 5) ∧
  ProperColorTriple (x 5) (w 4) (x 6) ∧
  ProperColorTriple (x 6) (w 5) (x 7)
  deriving Decidable

theorem old_proper_iff (w : Word) (x : Fin 3 → Color) :
    IsProper (oldField w x) ↔ OldExtension w x := by
  rw [proper_iff_vertex_triples old oldCoords old_coords_vertex]
  simp [OldExtension,oldField,oldCoords,oldStar,Fin.forall_fin_succ]

theorem new_proper_iff (w : Word) (x : Fin 9 → Color) :
    IsProper (newField w x) ↔ NewExtension w x := by
  rw [proper_iff_vertex_triples expanded newCoords new_coords_vertex]
  simp [NewExtension,newField,newCoords,newStar,Fin.forall_fin_succ,
    ProperColorTriple]
  tauto

theorem new_coloring_canonical (c : Coloring expanded) :
    c = newField (word c) (fun e => c.color (.inl (e,false))) := by
  apply Coloring.ext'
  funext d
  rcases d with ⟨e,b⟩ | p
  · cases b
    · rfl
    · exact c.invariant (e,false)
  · rfl

theorem extension_of_new_col {w : Word} (c : Col expanded w) :
    NewExtension w (fun e => c.1.color (.inl (e,false))) := by
  have hp := c.2.1
  rw [new_coloring_canonical c.1,c.2.2] at hp
  exact (new_proper_iff _ _).mp hp

theorem triple_third {a b c : Color} (h : ProperColorTriple a b c) : c = a+b :=
  ZigzagRing.third_eq_add h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2

/-- Two shared edge choices determine the whole rim by the cubic conservation law. -/
def seedEdges (w : Word) (s z : Color) : Fin 9 → Color :=
  let e0 := s+w 0
  let e1 := e0+z
  let e2 := e1+w 1
  let e3 := e2+w 2
  let e4 := e3+w 3
  let e5 := e4+z
  let e6 := e5+w 4
  ![e0,e1,e2,e3,e4,e5,e6,s,z]

theorem extension_seed {w : Word} {x : Fin 9 → Color} (h : NewExtension w x) :
    x = seedEdges w (x 7) (x 8) := by
  have x0 := triple_third h.1
  have x1 := triple_third h.2.1
  have x2 := triple_third h.2.2.1
  have x3 := triple_third h.2.2.2.1
  have x4 := triple_third h.2.2.2.2.1
  have x5 := triple_third h.2.2.2.2.2.1
  have x6 := triple_third h.2.2.2.2.2.2.1
  funext i
  fin_cases i <;> simp [seedEdges,x0,x1,x2,x3,x4,x5,x6]

def failedWord : Word := ![red,red,red,blue,red,blue]
def failedOldEdges : Fin 3 → Color := ![purple,blue,purple]

theorem failed_old_proper : OldExtension failedWord failedOldEdges := by decide +kernel

/-- Only the sixteen pairs of Tait-group seeds are checked, not all rim fields. -/
theorem failed_seeds : ∀ s z : Color,
    ¬ NewExtension failedWord (seedEdges failedWord s z) := by decide +kernel

theorem failed_new_extension (x : Fin 9 → Color) : ¬ NewExtension failedWord x := by
  intro h
  have hseed := h
  rw [extension_seed h] at hseed
  exact failed_seeds _ _ hseed

def oldFailedWitness : Col old failedWord :=
  ⟨oldField failedWord failedOldEdges,(old_proper_iff _ _).mpr failed_old_proper,rfl⟩

theorem new_failed_empty : IsEmpty (Col expanded failedWord) :=
  ⟨fun c => failed_new_extension _ (extension_of_new_col c)⟩

def oldRelation : Loose Unit Word := fun _ w => Col old w
def newRelation : Loose Unit Word := fun _ w => Col expanded w

/-- Keeping the six boundary observations fixed cannot transport every old witness. -/
theorem no_universal_fixed_boundary_cell :
    ¬ Nonempty (Cell (id : Unit → Unit) (id : Word → Word) oldRelation newRelation) := by
  rintro ⟨cell⟩
  exact new_failed_empty.false (cell.map (source := ()) (target := failedWord) oldFailedWitness)

def jointWord (a b : Color) : Word := ![a,b,b,a,b,b]
def jointOldEdges (a b : Color) : Fin 3 → Color := ![a+b,a,a+b]
def jointNewEdges (a b : Color) : Fin 9 → Color := ![b,a+b,a,a+b,b,a+b,a,a+b,a]

theorem joint_old_proper (a b : Color) (ha : a ≠ 0) (hb : b ≠ 0) (hab : a ≠ b) :
    OldExtension (jointWord a b) (jointOldEdges a b) := by
  have hn := add_ne_zero_of_ne hab
  have hl := add_ne_left_of_ne_zero hb (a := a)
  have hr := add_ne_right_of_ne_zero ha (b := b)
  simp_all [OldExtension,jointWord,jointOldEdges,ProperColorTriple,ne_comm]

theorem joint_new_proper (a b : Color) (ha : a ≠ 0) (hb : b ≠ 0) (hab : a ≠ b) :
    NewExtension (jointWord a b) (jointNewEdges a b) := by
  have hn := add_ne_zero_of_ne hab
  have hl := add_ne_left_of_ne_zero hb (a := a)
  have hr := add_ne_right_of_ne_zero ha (b := b)
  simp_all [NewExtension,jointWord,jointNewEdges,ProperColorTriple,ne_comm]

/-- The guard retains both shared colours and their positions in one joint word. -/
def guardedRelation : Loose Unit Word := fun _ w =>
  Σ a : Color, Σ b : Color,
    {_c : Col old w // a ≠ 0 ∧ b ≠ 0 ∧ a ≠ b ∧ w = jointWord a b}

/-- Symbolic reconstruction on the joint domain; all six port colours stay fixed. -/
def joint_cell : Cell (id : Unit → Unit) (id : Word → Word) guardedRelation newRelation where
  map := by
    rintro _ w ⟨a,b,c,h⟩
    refine ⟨newField w (jointNewEdges a b),?_,rfl⟩
    apply (new_proper_iff _ _).mpr
    rw [h.2.2.2]
    exact joint_new_proper a b h.1 h.2.1 h.2.2.1

end Mettapedia.GraphTheory.FourColor.FullereneL0ColourContract
