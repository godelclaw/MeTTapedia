import MettapediaFourColor.AnnularCapData

/-!
# Annuli assembled from arbitrary certified cap interfaces

The cap geometry is independent at the two ends. A sixteen-column
triangular annulus joins them at every natural length. Colouring and
reduction witnesses are absent from the definition of this class.
-/

namespace FourColor.CappedAnnulus

open SimpleGraph

abbrev CapData := AnnularCapData.Certified
abbrev Cap (T : CapData) := Fin T.size
abbrev Column := AnnularCapData.Column
abbrev Row (n : ℕ) := Fin (n + 1)
abbrev Vertex (left right : CapData) (n : ℕ) :=
  (Cap left ⊕ Cap right) ⊕ (Row n × Column)

def capSize (T : CapData) : ℕ := T.size
def capAdj (T : CapData) : Cap T → Cap T → Prop := T.graph.Adj
instance (T : CapData) : DecidableRel (capAdj T) := T.adjacencyDecidable
theorem cap_symm (T : CapData) (u v : Cap T) (edge : capAdj T u v) :
    capAdj T v u := edge.symm
theorem cap_loopless (T : CapData) (u : Cap T) : ¬ capAdj T u u := T.graph.irrefl
def attach (T : CapData) (side : Bool) : Cap T → Column → Prop := T.attach side
instance (T : CapData) (side : Bool) : DecidableRel (attach T side) := T.attachDecidable side

def endpoint {n : ℕ} (side : Bool) (i : Row n) : Prop := i.val = if side then n else 0

def rowAdj {n : ℕ} (u v : Row n × Column) : Prop :=
  (u.1 = v.1 ∧ (cycleGraph 16).Adj u.2 v.2) ∨
  (u.1.val + 1 = v.1.val ∧ (u.2 = v.2 ∨ u.2 = v.2 + 1)) ∨
  (v.1.val + 1 = u.1.val ∧ (v.2 = u.2 ∨ v.2 = u.2 + 1))

def adjacent (left right : CapData) (n : ℕ) : Vertex left right n → Vertex left right n → Prop
  | .inl (.inl u), .inl (.inl v) => capAdj left u v
  | .inl (.inr u), .inl (.inr v) => capAdj right u v
  | .inl (.inl u), .inr (i,c) => endpoint false i ∧ attach left false u c
  | .inl (.inr u), .inr (i,c) => endpoint true i ∧ attach right true u c
  | .inr (i,c), .inl (.inl u) => endpoint false i ∧ attach left false u c
  | .inr (i,c), .inl (.inr u) => endpoint true i ∧ attach right true u c
  | .inr u, .inr v => rowAdj u v
  | _, _ => False

instance (left right : CapData) (n : ℕ) : DecidableRel (adjacent left right n) := by
  rintro ((u | u) | ⟨i,c⟩) ((v | v) | ⟨j,d⟩) <;>
    dsimp only [adjacent,endpoint,rowAdj] <;> infer_instance

theorem adjacent_symm (left right : CapData) (n : ℕ) :
    ∀ u v, adjacent left right n u v → adjacent left right n v u := by
  rintro ((u | u) | ⟨i,c⟩) ((v | v) | ⟨j,d⟩) edge
  · exact cap_symm left u v edge
  · exact edge.elim
  · exact edge
  · exact edge.elim
  · exact cap_symm right u v edge
  · exact edge
  · exact edge
  · exact edge
  · rcases edge with ⟨same,around⟩ | next | prev
    · exact Or.inl ⟨same.symm,around.symm⟩
    · exact Or.inr (Or.inr next)
    · exact Or.inr (Or.inl prev)

theorem adjacent_loopless (left right : CapData) (n : ℕ) (v : Vertex left right n) :
    ¬ adjacent left right n v v := by
  rcases v with (v | v) | ⟨i,c⟩
  · exact cap_loopless left v
  · exact cap_loopless right v
  · simp [adjacent,rowAdj]

def graph (left right : CapData) (n : ℕ) : SimpleGraph (Vertex left right n) where
  Adj := adjacent left right n
  symm := ⟨adjacent_symm left right n⟩
  loopless := ⟨adjacent_loopless left right n⟩

instance (left right : CapData) (n : ℕ) : DecidableRel (graph left right n).Adj :=
  inferInstanceAs (DecidableRel (adjacent left right n))

instance (left right : CapData) (n : ℕ) : (graph left right n).LocallyFinite :=
  fun _v => Subtype.fintype _

@[simp] theorem adj_left (left right : CapData) (n : ℕ) (u v : Cap left) :
    (graph left right n).Adj (.inl (.inl u)) (.inl (.inl v)) ↔ capAdj left u v := Iff.rfl

@[simp] theorem adj_right (left right : CapData) (n : ℕ) (u v : Cap right) :
    (graph left right n).Adj (.inl (.inr u)) (.inl (.inr v)) ↔ capAdj right u v := Iff.rfl

@[simp] theorem adj_cross (left right : CapData) (n : ℕ) (u : Cap left) (v : Cap right) :
    ¬ (graph left right n).Adj (.inl (.inl u)) (.inl (.inr v)) := not_false

theorem vertex_count (left right : CapData) (n : ℕ) :
    Fintype.card (Vertex left right n) = capSize left + capSize right + 16 * (n + 1) := by
  simp only [Vertex,Cap,Row,Column,AnnularCapData.Column,capSize,
    Fintype.card_sum,Fintype.card_prod,Fintype.card_fin]
  omega

theorem unbounded (left right : CapData) (bound : ℕ) :
    ∃ n, bound < Fintype.card (Vertex left right n) := by
  refine ⟨bound,?_⟩
  rw [vertex_count]
  omega


end FourColor.CappedAnnulus
