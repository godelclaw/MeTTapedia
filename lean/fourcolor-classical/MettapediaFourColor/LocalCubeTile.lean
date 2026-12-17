import MettapediaFourColor.LocalSixEdits
import Mettapedia.GraphTheory.FourColor.TwoCellCycleObstruction

/-!
# Four-terminal pieces of the dodecahedron

Eight independent vertices are the corners of a cube. The other twelve
come in six pairs. Each pair sees the four corners of a square, two at
one endpoint and two at the other. We keep the order of the four wires.
-/
namespace FourColor.Augment.Local.Dod
open SimpleGraph Mettapedia.GraphTheory.FourColor TwoCellCycleObstruction
noncomputable section

abbrev V := Fin 20

structure Tile where
  a : V
  b : V
  c : V
  d : V
  x : V
  y : V
  deriving DecidableEq

def tiles : List Tile := [
  ⟨0,8,3,6,1,2⟩, ⟨3,17,6,15,4,5⟩, ⟨6,8,13,15,7,14⟩,
  ⟨8,13,0,11,9,10⟩, ⟨11,13,15,17,12,16⟩, ⟨11,17,0,3,18,19⟩]

def corners : List V := [0,3,6,8,11,13,15,17]

def Tile.wires (u : Tile) : List (V × V) :=
  [(u.a,u.x),(u.b,u.x),(u.c,u.y),(u.d,u.y),(u.x,u.y)]

def cables : List (V × V) := tiles.flatMap Tile.wires

def edge (z : V × V) := s(z.1,z.2)

theorem disjoint : (cables.map edge).Nodup := by decide +kernel

theorem real : ∀ u ∈ tiles,
    graph.Adj u.a u.x ∧ graph.Adj u.b u.x ∧ graph.Adj u.c u.y ∧ graph.Adj u.d u.y ∧
    graph.Adj u.x u.y ∧ u.a ≠ u.b ∧ u.c ≠ u.d ∧
    u.a ≠ u.y ∧ u.b ≠ u.y ∧ u.c ≠ u.x ∧ u.d ≠ u.x := by decide +kernel

theorem listed (i j : V) (h : graph.Adj i j) : s(i,j) ∈ cables.map edge := by
  have a : ∀ d : CubicRotationByteCertificate.Position 20,
      s(d.1,(code.mate d).1) ∈ cables.map edge := by decide +kernel
  obtain ⟨d,rfl,rfl⟩ := h
  exact a d

def index (E : Finset (Sym2 V)) (i j : V) := if s(i,j) ∈ E then 1 else 0

def Tile.load (u : Tile) (f : V → V → ℕ) :=
  f u.a u.x + f u.b u.x + f u.c u.y + f u.d u.y + f u.x u.y

def total (f : Tile → ℕ) := (tiles.map f).sum

theorem mono {f g : Tile → ℕ} (h : ∀ u ∈ tiles, f u ≤ g u) : total f ≤ total g := by
  unfold total
  generalize tiles = l at *
  induction l with
  | nil => exact le_rfl
  | cons u l ih =>
    simp only [List.map_cons,List.sum_cons]
    exact Nat.add_le_add (h _ (by simp)) (ih fun i e => h i (by simp [e]))

theorem plus (f g : Tile → ℕ) :
    total (fun u => f u + g u) = total f + total g := List.sum_map_add

theorem bill (E : Finset (Sym2 V)) :
    total (fun u => u.load (index E)) ≤ E.card := by
  have h := Finset.card_le_card (show (cables.map edge).toFinset.filter (· ∈ E) ⊆ E
    from fun _ m => (Finset.mem_filter.mp m).2)
  rw [Finset.card_filter, List.sum_toFinset _ disjoint] at h
  suffices total (fun u => u.load (index E)) =
      ((cables.map edge).map (fun i => if i ∈ E then 1 else 0)).sum from this ▸ h
  simp only [total,cables,tiles,List.flatMap_cons,List.flatMap_nil,Tile.wires,
    List.cons_append,List.nil_append,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
    Tile.load,index,edge,Nat.add_zero,Nat.add_assoc]

abbrev Quad := F2 → F2 → F2 → F2 → ℕ

def charge (q : V → F2) (f : Quad) (u : Tile) := f (q u.a) (q u.b) (q u.c) (q u.d)

def bit (a : F2) := if a = 0 then 0 else 1

def pop (q : V → F2) := (corners.map fun i => bit (q i)).sum

def split (a b : F2) := if a = b then 0 else 1

def same (a b : F2) := if a = b then 1 else 0

/-- Least number of crossed wires on this tile. -/
def cut : Quad := fun a b c d =>
  if a = b ∧ c = d then split a c else split a b + split c d

/-- Most selected internal sites at minimum cost. -/
def allowance : Quad := fun a b c d =>
  if a = b ∧ c = d then bit a + bit c
  else if a = b then 2 * bit a else if c = d then 2 * bit c else 2

/-- Least number of uncut wires. -/
def price : Quad := fun a b c d =>
  if a = b ∧ c = d then same a c else split a b + split c d

/-- A split requires a new edge and releases the common middle. -/
def loss : Quad := fun a b c d =>
  if a = b ∧ c = d then 0 else 1 + split a b + split c d

def load (f : F2 → F2 → ℕ) (a b c d x y : F2) :=
  f a x + f b x + f c y + f d y + f x y

theorem local_cost : ∀ a b c d x y : F2,
    cut a b c d ≤ load split a b c d x y ∧
    bit x + bit y + cut a b c d ≤ load split a b c d x y + allowance a b c d ∧
    (a = 0 → b = 0 → c = 0 → d = 0 →
      (bit x + bit y) + (bit x + bit y) ≤ load split a b c d x y) ∧
    price a b c d ≤ load same a b c d x y := by decide +kernel

end
end FourColor.Augment.Local.Dod
