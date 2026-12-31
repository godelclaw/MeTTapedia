import MettapediaFourColor.LocalDoorLock

/-!
# The actual graph behind the cap interface

We work with an edge set for each cap, the common diamond and their
union. The directed representatives only specify the edges once.
The graph is simple and undirected. An input colouring certifies that
no loop has been silently discarded.
-/
namespace FourColor.Augment.Local.Port.Door
open SimpleGraph
set_option backward.isDefEq.respectTransparency false
variable {A B V : Type} {D : Panel A} {E : Panel B}

def Apart (p : V → C) := {e : V × V | p e.1 ≠ p e.2}

structure Network (D : Panel A) where
  edges : ∀ {T : Type}, T → T → T → T → (A → T) → Set (T × T)
  exact_edges : ∀ {T : Type} (p : T → C) x y a b f,
    edges x y a b f ⊆ Apart p ↔ D (p x) (p y) (p a) (p b) (p ∘ f)

def pole_net : Network Pole where
  edges x y a b f := {(f (),x)} ∪ {(f (),y)} ∪ {(f (),a)} ∪ {(f (),b)}
  exact_edges p x y a b f := by
    simp only [Set.union_subset_iff,Set.singleton_subset_iff,Apart,Set.mem_ofPred,Pole,
      Function.comp_apply,and_assoc]

open Place

def band_net (G : SimpleGraph V) (s t : V) : Network (Band G s t) where
  edges x y a b f :=
    {(f left,x)} ∪ {(f left,a)} ∪ {(f right,y)} ∪ {(f right,b)} ∪
    {(f (peg s),a)} ∪ {(f (peg s),b)} ∪ {(f (peg t),x)} ∪ {(f (peg t),y)} ∪
    (⋃ i, {(f left,f (peg i))} ∪ {(f right,f (peg i))}) ∪
    (⋃ i, ⋃ j, ⋃ (_ : G.Adj i j), {(f (peg i),f (peg j))})
  exact_edges p x y a b f := by
    simp only [Set.union_subset_iff,Set.iUnion_subset_iff,Set.singleton_subset_iff,
      Apart,Set.mem_ofPred,Band,Function.comp_apply,and_assoc]

def diamond (f : Fin 10 → V) : Set (V × V) :=
  {(f 0,f 2)} ∪ {(f 0,f 3)} ∪ {(f 0,f 4)} ∪ {(f 1,f 5)} ∪
  {(f 1,f 6)} ∪ {(f 1,f 7)} ∪ {(f 2,f 3)} ∪ {(f 3,f 4)} ∪
  {(f 5,f 6)} ∪ {(f 6,f 7)} ∪ {(f 2,f 5)} ∪ {(f 4,f 7)} ∪
  {(f 8,f 9)} ∪ {(f 8,f 2)} ∪ {(f 8,f 3)} ∪ {(f 8,f 5)} ∪
  {(f 8,f 6)} ∪ {(f 9,f 3)} ∪ {(f 9,f 4)} ∪ {(f 9,f 6)} ∪
  {(f 9,f 7)}

theorem diamond_iff (p : V → C) (f : Fin 10 → V) :
    diamond f ⊆ Apart p ↔ Core (p ∘ f) := by
  simp only [diamond,Set.union_subset_iff,Set.singleton_subset_iff,Apart,Set.mem_ofPred,Core,
    Function.comp_apply,and_assoc]

inductive Node (A B : Type) where
  | axis (i : Fin 10)
  | up (i : A)
  | down (i : B)

open Node

def layout (d : Network D) (e : Network E) : Set (Node A B × Node A B) :=
  diamond axis ∪ d.edges (axis 0) (axis 1) (axis 2) (axis 5) up ∪
    e.edges (axis 0) (axis 1) (axis 4) (axis 7) down

def graph (d : Network D) (e : Network E) : SimpleGraph (Node A B) :=
  SimpleGraph.fromRel (fun i j => (i,j) ∈ layout d e)

def read (p : Node A B → C) : Field A B :=
  ⟨p ∘ axis,p ∘ up,p ∘ down⟩

def Field.all (w : Field A B) : Node A B → C
  | axis i => w.stem i
  | up i => w.north i
  | down i => w.south i

@[simp] theorem Field.read_all (w : Field A B) : read w.all = w := rfl
@[simp] theorem all_read (p : Node A B → C) : (read p).all = p := by
  funext i
  cases i <;> rfl

theorem layout_iff (d : Network D) (e : Network E) (p : Node A B → C) :
    layout d e ⊆ Apart p ↔ Valid D E (read p) := by
  rw [layout,Set.union_subset_iff,Set.union_subset_iff,d.exact_edges,e.exact_edges,
    diamond_iff,and_assoc]
  rfl

def Legal (H : SimpleGraph V) (p : V → C) := ∀ ⦃i j⦄, H.Adj i j → p i ≠ p j

def Realised (d : Network D) (e : Network E) := ∃ p, layout d e ⊆ Apart p

theorem legal_iff {d : Network D} {e : Network E} (s : Realised d e) (p : Node A B → C) :
    Legal (graph d e) p ↔ Valid D E (read p) := by
  rw [← layout_iff d e]
  constructor
  · obtain ⟨w,h⟩ := s
    intro ok ij hit
    obtain ⟨i,j⟩ := ij
    have ne : w i ≠ w j := h hit
    exact ok (show (graph d e).Adj i j from ⟨fun eq => ne (congrArg _ eq),.inl hit⟩)
  intro sub i j f
  rcases f.2 with a|a
  · exact sub a
  exact Ne.symm (sub a : p j ≠ p i)

end FourColor.Augment.Local.Port.Door
