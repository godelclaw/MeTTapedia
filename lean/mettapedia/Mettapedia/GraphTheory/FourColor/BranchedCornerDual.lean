import Mettapedia.GraphTheory.FourColor.FullereneB00ColourContract
import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex

/-! # The seven-port dual of a branched patch with its shared corner

The literal B₀,₀ rim and both chords are retained. Its two adjacent exterior
ports become edges to the same added corner, leaving seven ordered ports.
The complete cubic stars are sides of thirteen specified dual triangles.
Every proper colouring of that dual graph yields a proper dart colouring;
restriction recovers an actual colouring of the original twelve-vertex patch.

This is colouring-witness transport. Geometric occurrence, exterior repair
histories and strict map reduction are separate obligations.
-/

namespace Mettapedia.GraphTheory.FourColor.BranchedCornerDual

open scoped Matrix
open GoertzelV24PortTangleGluing GoertzelV24PortTangleGluing.PortTangle
open FullereneL0ColourContract

abbrev Interior := Fin 16 × Bool
abbrev Dart := Interior ⊕ Fin 7

def start : Fin 16 → Fin 13 := ![0,1,2,3,4,5,6,7,8,9,10,11,2,3,1,4]
def finish : Fin 16 → Fin 13 := ![1,2,3,4,5,6,7,8,9,10,11,0,10,7,12,12]
def portVertex : Fin 7 → Fin 13 := ![0,12,5,6,8,9,11]

def vertex : Dart → Fin 13
  | .inl (e,b) => if b then finish e else start e
  | .inr p => portVertex p

def patch : PortTangle (Fin 13) Interior (Fin 7) where
  vert := vertex
  alpha := FullereneL0ColourContract.flip
  alpha_involutive := by rintro ⟨e,b⟩; cases b <;> rfl
  alpha_fixfree := by
    rintro ⟨e,b⟩
    cases b <;> simp [FullereneL0ColourContract.flip]
  no_self_loops := by decide +kernel

/-- The original cyclic stars, with the actual shared corner added. -/
def star (s : Fin 13 × Fin 3) : Dart :=
  ![![.inl (11,true),.inl (0,false),.inr 0],
    ![.inl (0,true),.inl (1,false),.inl (14,false)],
    ![.inl (1,true),.inl (12,false),.inl (2,false)],
    ![.inl (2,true),.inl (13,false),.inl (3,false)],
    ![.inl (3,true),.inl (4,false),.inl (15,false)],
    ![.inl (4,true),.inl (5,false),.inr 2],
    ![.inl (5,true),.inl (6,false),.inr 3],
    ![.inl (6,true),.inl (13,true),.inl (7,false)],
    ![.inl (7,true),.inl (8,false),.inr 4],
    ![.inl (8,true),.inl (9,false),.inr 5],
    ![.inl (9,true),.inl (12,true),.inl (10,false)],
    ![.inl (10,true),.inl (11,false),.inr 6],
    ![.inl (15,true),.inr 1,.inl (14,true)]] s.1 s.2

def slot : Dart → Fin 13 × Fin 3
  | .inl (e,false) =>
      ![(0,1),(1,1),(2,2),(3,2),(4,1),(5,1),(6,1),(7,2),
        (8,1),(9,1),(10,2),(11,1),(2,1),(3,1),(1,2),(4,2)] e
  | .inl (e,true) =>
      ![(1,0),(2,0),(3,0),(4,0),(5,0),(6,0),(7,0),(8,0),
        (9,0),(10,0),(11,0),(0,0),(10,1),(7,1),(12,2),(12,0)] e
  | .inr p => ![(0,2),(12,1),(5,2),(6,2),(8,2),(9,2),(11,2)] p

def coords : Dart ≃ Fin 13 × Fin 3 where
  toFun := slot
  invFun := star
  left_inv := by decide +kernel
  right_inv := by decide +kernel

theorem coords_vertex : ∀ d, patch.vert d = (coords d).1 := by decide +kernel

def edgeFaces : Fin 16 → Fin 11 × Fin 11 :=
  ![(1,7),(7,10),(8,10),(9,10),(2,9),(3,9),(4,9),(4,8),
    (5,8),(6,8),(6,7),(0,7),(7,8),(8,9),(1,10),(2,10)]
def portFaces : Fin 7 → Fin 11 × Fin 11 :=
  ![(0,1),(1,2),(2,3),(3,4),(4,5),(5,6),(6,0)]
def faces : Dart → Fin 11 × Fin 11 :=
  Sum.elim (fun d => edgeFaces d.1) portFaces

/-- Dual vertices are labelled boundary first, then the four internal roles. -/
def dual : SimpleGraph (Fin 11) where
  Adj v w := v ≠ w ∧
    ((∃ e, edgeFaces e = (v,w) ∨ edgeFaces e = (w,v)) ∨
      ∃ p, portFaces p = (v,w) ∨ portFaces p = (w,v))
  symm := ⟨by intro v w; simp only [ne_comm, or_comm]; exact fun h => h⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

instance : DecidableRel dual.Adj := by unfold dual; infer_instance

/-- Each row lists a facial triangle in the order of the original cubic star. -/
def corner : Fin 13 → Fin 3 → Fin 11 :=
  ![![0,7,1],![1,7,10],![10,7,8],![10,8,9],![10,9,2],
    ![2,9,3],![3,9,4],![4,9,8],![4,8,5],![5,8,6],
    ![6,8,7],![6,7,0],![10,2,1]]

theorem triangle_sides : ∀ v s,
    faces (star (v,s)) = (corner v s,corner v (s+1)) ∨
      faces (star (v,s)) = (corner v (s+1),corner v s) := by decide +kernel

theorem triangle_adjacency : ∀ v s, dual.Adj (corner v s) (corner v (s+1)) := by
  decide +kernel

def field (k : dual.Coloring Color) : Coloring patch where
  color d := k (faces d).1 + k (faces d).2
  invariant := by rintro ⟨e,b⟩; cases b <;> rfl

theorem field_at_star (k : dual.Coloring Color) (v : Fin 13) (s : Fin 3) :
    (field k).color (star (v,s)) = k (corner v s) + k (corner v (s+1)) := by
  rcases triangle_sides v s with h | h
  · change k (faces (star (v,s))).1 + k (faces (star (v,s))).2 = _
    rw [h]
  · change k (faces (star (v,s))).1 + k (faces (star (v,s))).2 = _
    rw [h]
    exact add_comm _ _

private theorem difference_triple (a b c : Color)
    (ab : a ≠ b) (bc : b ≠ c) (ca : c ≠ a) :
    ProperColorTriple (a+b) (b+c) (c+a) := by
  have finite : ∀ a b c : Color, a ≠ b → b ≠ c → c ≠ a →
      ProperColorTriple (a+b) (b+c) (c+a) := by decide +kernel
  exact finite a b c ab bc ca

/-- All colours of one dual witness are transported together. -/
theorem field_proper (k : dual.Coloring Color) : IsProper (field k) := by
  rw [proper_iff_vertex_triples patch coords coords_vertex]
  intro v
  change ProperColorTriple ((field k).color (star (v,0)))
    ((field k).color (star (v,1))) ((field k).color (star (v,2)))
  rw [field_at_star,field_at_star,field_at_star]
  exact difference_triple _ _ _
    (k.valid (triangle_adjacency v 0))
    (k.valid (triangle_adjacency v 1))
    (k.valid (triangle_adjacency v 2))

theorem field_word (k : dual.Coloring Color) (p : Fin 7) :
    word (field k) p = k (portFaces p).1 + k (portFaces p).2 := rfl

def originalDart : FullereneB00ColourContract.Dart → Dart
  | .inl (e,b) => .inl (e.castLE (by decide),b)
  | .inr p => ![.inr 0,.inl (14,false),.inl (15,false),
      .inr 2,.inr 3,.inr 4,.inr 5,.inr 6] p

theorem originalDart_injective : Function.Injective originalDart := by decide +kernel
theorem original_vertex : ∀ d,
    patch.vert (originalDart d) =
      (FullereneB00ColourContract.patch.vert d).castLE (by decide) := by decide +kernel

/-- Removing the added corner recovers the original rim and both chord edges. -/
def restrict (c : Coloring patch) : Coloring FullereneB00ColourContract.patch where
  color d := c.color (originalDart d)
  invariant := by
    rintro ⟨e,b⟩
    exact c.invariant (e.castLE (by decide),b)

theorem restrict_proper (c : Coloring patch) (proper : IsProper c) :
    IsProper (restrict c) := by
  refine ⟨fun d => proper.1 (originalDart d), ?_⟩
  intro d e hv hne
  apply proper.2
  · rw [original_vertex,original_vertex,hv]
  · exact originalDart_injective.ne hne

def originalWord (c : Coloring patch) : Fin 8 → Color :=
  ![word c 0,c.color (.inl (14,false)),c.color (.inl (15,false)),
    word c 2,word c 3,word c 4,word c 5,word c 6]

/-- The two absorbed port colours remain joint internal-edge observations. -/
theorem restrict_word (c : Coloring patch) : word (restrict c) = originalWord c := by
  funext p
  fin_cases p <;> rfl

end Mettapedia.GraphTheory.FourColor.BranchedCornerDual
