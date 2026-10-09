import Mettapedia.GraphTheory.FourColor.FullereneL0ColourContract

/-! # The literal eight-port B₀,₀ colouring contract

The twelve-vertex rim has two retained chords and eight ordered ports.
Three shared edge colours determine every interior edge by cubic conservation.
The word `(c,b,a,b,c,a,a,a)` has no extension when `(a,b,c)` is a proper
nonzero colour triple. This excludes fixed-port reconstruction for that word;
it does not exclude repair in the actual open exterior.

The construction is B₀,₀ in Brinkmann, Goedgebeur and McKay,
*The Generation of Fullerenes*, arXiv:1207.7010v2, Figures 1 and 2,
following Hasheminezhad, Fleischner and McKay (2008).
-/

namespace Mettapedia.GraphTheory.FourColor.FullereneB00ColourContract

open scoped Matrix
open GoertzelV24PortTangleGluing GoertzelV24PortTangleGluing.PortTangle
open FullereneL0ColourContract

abbrev Word := Fin 8 → Color
abbrev Interior := Fin 14 × Bool
abbrev Dart := Interior ⊕ Fin 8

def start : Fin 14 → Fin 12 := ![0,1,2,3,4,5,6,7,8,9,10,11,2,3]
def finish : Fin 14 → Fin 12 := ![1,2,3,4,5,6,7,8,9,10,11,0,10,7]
def portVertex : Fin 8 → Fin 12 := ![0,1,4,5,6,8,9,11]

def vertex : Dart → Fin 12
  | .inl (e,b) => if b then finish e else start e
  | .inr p => portVertex p

def patch : PortTangle (Fin 12) Interior (Fin 8) where
  vert := vertex
  alpha := FullereneL0ColourContract.flip
  alpha_involutive := by rintro ⟨e,b⟩; cases b <;> rfl
  alpha_fixfree := by rintro ⟨e,b⟩; cases b <;> simp [FullereneL0ColourContract.flip]
  no_self_loops := by decide +kernel

/-- All three incidences of each rim vertex, including both chord ends. -/
def star (s : Fin 12 × Fin 3) : Dart :=
  ![![.inl (11,true),.inl (0,false),.inr 0],
    ![.inl (0,true),.inl (1,false),.inr 1],
    ![.inl (1,true),.inl (12,false),.inl (2,false)],
    ![.inl (2,true),.inl (13,false),.inl (3,false)],
    ![.inl (3,true),.inl (4,false),.inr 2],
    ![.inl (4,true),.inl (5,false),.inr 3],
    ![.inl (5,true),.inl (6,false),.inr 4],
    ![.inl (6,true),.inl (13,true),.inl (7,false)],
    ![.inl (7,true),.inl (8,false),.inr 5],
    ![.inl (8,true),.inl (9,false),.inr 6],
    ![.inl (9,true),.inl (12,true),.inl (10,false)],
    ![.inl (10,true),.inl (11,false),.inr 7]] s.1 s.2

def slot : Dart → Fin 12 × Fin 3
  | .inl (e,false) =>
      ![(0,1),(1,1),(2,2),(3,2),(4,1),(5,1),(6,1),(7,2),
        (8,1),(9,1),(10,2),(11,1),(2,1),(3,1)] e
  | .inl (e,true) =>
      ![(1,0),(2,0),(3,0),(4,0),(5,0),(6,0),(7,0),(8,0),
        (9,0),(10,0),(11,0),(0,0),(10,1),(7,1)] e
  | .inr p => ![(0,2),(1,2),(4,2),(5,2),(6,2),(8,2),(9,2),(11,2)] p

def coords : Dart ≃ Fin 12 × Fin 3 where
  toFun := slot
  invFun := star
  left_inv := by decide +kernel
  right_inv := by decide +kernel

theorem coords_vertex : ∀ d, patch.vert d = (coords d).1 := by decide +kernel

def field (w : Word) (x : Fin 14 → Color) : Coloring patch where
  color := Sum.elim (fun d => x d.1) w
  invariant := fun _ => rfl

def extra (w : Word) (x : Fin 14 → Color) : Fin 12 → Color :=
  ![w 0,w 1,x 12,x 13,w 2,w 3,w 4,x 13,w 5,w 6,x 12,w 7]

def Extension (w : Word) (x : Fin 14 → Color) : Prop :=
  ∀ v : Fin 12, ProperColorTriple
    (x ⟨(v.val+11)%12,by omega⟩) (extra w x v) (x ⟨v.val,by omega⟩)
  deriving Decidable

theorem proper_iff (w : Word) (x : Fin 14 → Color) :
    IsProper (field w x) ↔ Extension w x := by
  rw [proper_iff_vertex_triples patch coords coords_vertex]
  simp [Extension,field,coords,star,extra,Fin.forall_fin_succ,ProperColorTriple]
  tauto

theorem colouring_canonical (c : Coloring patch) :
    c = field (word c) (fun e => c.color (.inl (e,false))) := by
  apply Coloring.ext'
  funext d
  rcases d with ⟨e,b⟩ | p
  · cases b
    · rfl
    · exact c.invariant (e,false)
  · rfl

theorem extension_of_col {w : Word} (c : Col patch w) :
    Extension w (fun e => c.1.color (.inl (e,false))) := by
  have hp := c.2.1
  rw [colouring_canonical c.1,c.2.2] at hp
  exact (proper_iff _ _).mp hp

/-- One rim seed and the two actual chord colours determine the whole patch. -/
def seedEdges (w : Word) (s u v : Color) : Fin 14 → Color :=
  let x0 := s+w 0
  let x1 := x0+w 1
  let x2 := x1+u
  let x3 := x2+v
  let x4 := x3+w 2
  let x5 := x4+w 3
  let x6 := x5+w 4
  let x7 := x6+v
  let x8 := x7+w 5
  let x9 := x8+w 6
  let x10 := x9+u
  ![x0,x1,x2,x3,x4,x5,x6,x7,x8,x9,x10,s,u,v]

theorem extension_seed {w : Word} {x : Fin 14 → Color} (h : Extension w x) :
    x = seedEdges w (x 11) (x 12) (x 13) := by
  have h0 := triple_third (h 0)
  have h1 := triple_third (h 1)
  have h2 := triple_third (h 2)
  have h3 := triple_third (h 3)
  have h4 := triple_third (h 4)
  have h5 := triple_third (h 5)
  have h6 := triple_third (h 6)
  have h7 := triple_third (h 7)
  have h8 := triple_third (h 8)
  have h9 := triple_third (h 9)
  have h10 := triple_third (h 10)
  change x 0 = x 11+w 0 at h0
  change x 1 = x 0+w 1 at h1
  change x 2 = x 1+x 12 at h2
  change x 3 = x 2+x 13 at h3
  change x 4 = x 3+w 2 at h4
  change x 5 = x 4+w 3 at h5
  change x 6 = x 5+w 4 at h6
  change x 7 = x 6+x 13 at h7
  change x 8 = x 7+w 5 at h8
  change x 9 = x 8+w 6 at h9
  change x 10 = x 9+x 12 at h10
  funext i
  fin_cases i <;> simp [seedEdges,h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10]

def failedWord (a b c : Color) : Word := ![c,b,a,b,c,a,a,a]

/-- Sixty-four three-seed choices, rather than a table of complete colourings. -/
theorem failed_seed (a b c : Color) (h : ProperColorTriple a b c) (s u v : Color) :
    ¬ Extension (failedWord a b c) (seedEdges (failedWord a b c) s u v) := by
  have small : ∀ a b c : Color, ProperColorTriple a b c → ∀ s u v : Color,
      ¬ Extension (failedWord a b c) (seedEdges (failedWord a b c) s u v) := by
    decide +kernel
  exact small a b c h s u v

theorem failed_no_extension (a b c : Color) (h : ProperColorTriple a b c) :
    IsEmpty (Col patch (failedWord a b c)) := by
  constructor
  intro col
  have hp := extension_of_col col
  have he := extension_seed hp
  exact failed_seed a b c h _ _ _ (he ▸ hp)

end Mettapedia.GraphTheory.FourColor.FullereneB00ColourContract
