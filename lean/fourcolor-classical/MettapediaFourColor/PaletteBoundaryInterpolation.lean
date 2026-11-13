import MettapediaFourColor.JunctionStripPatterns
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Data.Finset.Max

/-!
# Palette changes across an arbitrarily shaped four-layer region

An injective three-colour palette can exchange one image with the spare
fourth colour. The old and new palettes remain compatible across every
edge whose source hues differ. Three such exchanges realize a transposition;
four realize a three-cycle.

Distance layers therefore carry any boundary palette back to the common
source palette. The graph and the boundary may have arbitrary shape. The
source three-colouring is an explicit hypothesis; this is not a source
colouring theorem for spherical graphs containing odd-degree defects.
-/
namespace FourColor.PaletteBoundaryInterpolation
open TriangularColourFlux SimpleGraph
open JunctionStripPatterns (Phase permutation)
noncomputable section

def moves : Phase → List Colour :=
  ![[],[1,2,1],[0,1,0],[0,1,2,0],[0,2,1,0],[0,2,0]]

def initial (p : Phase) (c : Colour) : Colour :=
  if c=3 then 3 else (permutation p ⟨c.val%3,Nat.mod_lt _ (by decide)⟩).castSucc

def exchange (f : Colour → Colour) (a : Colour) : Colour → Colour :=
  fun c => f (Equiv.swap a 3 c)

def path (p : Phase) (n : ℕ) : Colour → Colour :=
  ((moves p).take n).foldl exchange (initial p)

theorem at_boundary : ∀ (p : Phase) (a : Hue),
    path p 0 a.castSucc = (permutation p a).castSucc := by decide +kernel

theorem at_base : ∀ (p : Phase) (a : Hue),
    path p 4 a.castSucc = a.castSucc := by decide +kernel

/-- The check concerns six short permutation words, not graph colourings. -/
theorem adjacent_palettes : ∀ (p : Phase) (i j : Fin 5) (a b : Hue),
    i.val ≤ j.val+1 → j.val ≤ i.val+1 → a ≠ b →
    path p i.val a.castSucc ≠ path p j.val b.castSucc := by decide +kernel

variable {V : Type*} (G : SimpleGraph V)

def layered (source : G.Coloring Hue) (p : Phase) (layer : V → Fin 5)
    (near : ∀ {v w}, G.Adj v w →
      (layer v).val ≤ (layer w).val + 1 ∧ (layer w).val ≤ (layer v).val + 1) :
    G.Coloring Colour := .mk (fun v => path p (layer v).val (source v).castSucc) (by
  intro v w edge
  exact adjacent_palettes p (layer v) (layer w) (source v) (source w)
    (near edge).1 (near edge).2 (source.valid edge))

def distance (region : Finset V) (nonempty : region.Nonempty) (v : V) : ℕ :=
  (region.image (fun a => G.dist a v)).min' (nonempty.image _)

theorem distance_realized (region : Finset V) (nonempty : region.Nonempty) (v : V) :
    ∃ a ∈ region, distance G region nonempty v = G.dist a v := by
  obtain ⟨a,member,same⟩ := Finset.mem_image.mp
    ((region.image (fun a => G.dist a v)).min'_mem (nonempty.image _))
  exact ⟨a,member,same.symm⟩

theorem distance_le (region : Finset V) (nonempty : region.Nonempty)
    (v a : V) (member : a ∈ region) :
    distance G region nonempty v ≤ G.dist a v :=
  (region.image (fun a => G.dist a v)).min'_le _ (Finset.mem_image.mpr ⟨a,member,rfl⟩)

theorem distance_zero (region : Finset V) (nonempty : region.Nonempty)
    {v : V} (member : v ∈ region) : distance G region nonempty v = 0 := by
  have small := distance_le G region nonempty v v member
  have bound : distance G region nonempty v ≤ 0 := by simpa using small
  omega

theorem distance_adj (connected : G.Connected)
    (region : Finset V) (nonempty : region.Nonempty) {v w : V} (edge : G.Adj v w) :
    distance G region nonempty v ≤ distance G region nonempty w+1 ∧
    distance G region nonempty w ≤ distance G region nonempty v+1 := by
  have step {v w : V} (edge : G.Adj v w) :
      distance G region nonempty w ≤ distance G region nonempty v+1 := by
    obtain ⟨a,member,same⟩ := distance_realized G region nonempty v
    have bound := distance_le G region nonempty w a member
    have triangle := connected.dist_triangle (u := a) (v := v) (w := w)
    have one : G.dist v w=1 := dist_eq_one_iff_adj.mpr edge
    omega
  exact ⟨step edge.symm,step edge⟩

def layer (region : Finset V) (nonempty : region.Nonempty) (v : V) : Fin 5 :=
  ⟨min 4 (distance G region nonempty v),by omega⟩

theorem layers_adj (connected : G.Connected)
    (region : Finset V) (nonempty : region.Nonempty) {v w : V} (edge : G.Adj v w) :
    (layer G region nonempty v).val ≤ (layer G region nonempty w).val+1 ∧
    (layer G region nonempty w).val ≤ (layer G region nonempty v).val+1 := by
  have := distance_adj G connected region nonempty edge
  change min 4 _ ≤ min 4 _+1 ∧ min 4 _ ≤ min 4 _+1
  omega

def colouring (connected : G.Connected) (source : G.Coloring Hue) (p : Phase)
    (region : Finset V) (nonempty : region.Nonempty) : G.Coloring Colour :=
  layered G source p (layer G region nonempty)
    (fun edge => layers_adj G connected region nonempty edge)

theorem boundary_contract (connected : G.Connected) (source : G.Coloring Hue)
    (p : Phase) (region : Finset V) (nonempty : region.Nonempty) {v : V}
    (member : v ∈ region) :
    colouring G connected source p region nonempty v =
      (permutation p (source v)).castSucc := by
  change path p (min 4 (distance G region nonempty v)) (source v).castSucc = _
  rw [distance_zero G region nonempty member]
  exact at_boundary p (source v)

theorem unchanged_far (connected : G.Connected) (source : G.Coloring Hue)
    (p : Phase) (region : Finset V) (nonempty : region.Nonempty) {v : V}
    (far : 4 ≤ distance G region nonempty v) :
    colouring G connected source p region nonempty v = (source v).castSucc := by
  change path p (min 4 (distance G region nonempty v)) (source v).castSucc = _
  rw [Nat.min_eq_left far]
  exact at_base p (source v)

/-- Four units of actual graph distance suffice for two prescribed
palettes. The field is constructed; no extension witness is a hypothesis. -/
theorem two_domains (connected : G.Connected) (source : G.Coloring Hue)
    (p : Phase) (left right : Finset V) (nonempty : left.Nonempty)
    (apart : ∀ a ∈ left, ∀ b ∈ right, 4 ≤ G.dist a b) :
    ∃ C : G.Coloring Colour,
      (∀ a ∈ left, C a = (permutation p (source a)).castSucc) ∧
      (∀ b ∈ right, C b = (source b).castSucc) := by
  refine ⟨colouring G connected source p left nonempty,?_,?_⟩
  · intro a member
    exact boundary_contract G connected source p left nonempty member
  · intro b member
    obtain ⟨a,ha,same⟩ := distance_realized G left nonempty b
    exact unchanged_far G connected source p left nonempty (same ▸ apart a ha b member)

end
end FourColor.PaletteBoundaryInterpolation
