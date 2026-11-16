import MettapediaFourColor.TriangularPaletteLayers
import MettapediaFourColor.JunctionFiveGeometry

/-!
# The common palette argument on the actual junction graph

Only the literal coordinates, edges, sectors and ports of the existing
junction are reused. The source field is its coordinate three-colouring;
the new common field comes from palette words and affine layers.
-/
namespace FourColor.PaletteJunction
open TriangularColourFlux JunctionStripPatterns
noncomputable section

abbrev Vertex := JunctionFive.Vertex
abbrev Context := JunctionFive.Context
abbrev Port := JunctionFive.Port
abbrev Palette := PaletteWordRepair.Palette
abbrev Script := PaletteWordRepair.Script

private theorem hue_edges : ∀ e : Fin 249,
    JunctionFive.hueIndex (JunctionFive.edge e).1 ≠
      JunctionFive.hueIndex (JunctionFive.edge e).2 := by decide +kernel

def source : JunctionFive.graph.Coloring Hue := .mk JunctionFive.hueIndex (by
  intro v w edge
  have ne := hue_edges ⟨JunctionFive.locate v w%249,Nat.mod_lt _ (by decide)⟩
  rcases JunctionFive.edge_complete v w edge with same | same
  · change JunctionFive.edge _ = (v,w) at same
    simpa only [same] using ne
  · change JunctionFive.edge _ = (w,v) at same
    exact (show JunctionFive.hueIndex w ≠ JunctionFive.hueIndex v by
      simpa only [same] using ne).symm)

def rank (i : Fin 3) (v : Vertex) : Fin 4 :=
  TriangularPaletteLayers.rank i (JunctionFive.point v)

theorem layers_lipschitz (i : Fin 3) {v w : Vertex} (edge : JunctionFive.graph.Adj v w) :
    (rank i v).val ≤ (rank i w).val+1 ∧ (rank i w).val ≤ (rank i v).val+1 :=
  TriangularPaletteLayers.lipschitz i _ _ edge

theorem layers_separate (i j : Fin 3) (different : i ≠ j) (v w : Vertex)
    (left : (rank i v).val < 3) (right : (rank j w).val < 3) :
    ¬JunctionFive.graph.Adj v w ∧ v ≠ w := by
  have supplied := TriangularPaletteLayers.separate i j different
    (JunctionFive.point v) (JunctionFive.point w) left right
  exact ⟨supplied.1,fun same => supplied.2 (congrArg JunctionFive.point same)⟩

private theorem initial_bijective : ∀ p : Phase,
    Function.Bijective (PaletteBoundaryInterpolation.initial p) := by decide +kernel

def palette (p : Phase) : Palette :=
  Equiv.ofBijective (PaletteBoundaryInterpolation.initial p) (initial_bijective p)

def initial (c : Context) : Fin 3 → Palette :=
  ![palette 0,palette (JunctionFive.first c),palette (JunctionFive.second c)]

theorem boundary_rank : ∀ (v : Vertex) (small : JunctionFive.sector v < 3),
    rank ⟨JunctionFive.sector v,small⟩ v = 0 := by decide +kernel

theorem initial_boundary : ∀ (c : Context) (v : Vertex)
    (small : JunctionFive.sector v < 3),
    initial c ⟨JunctionFive.sector v,small⟩ (source v).castSucc =
      JunctionFive.exterior c v := by decide +kernel

def colouring (c : Context) (scripts : Fin 3 → Script) (centre : Palette)
    (finish : ∀ i, PaletteWordRepair.walk (initial c i) (scripts i) 3 = centre) :
    JunctionFive.graph.Coloring Colour :=
  PaletteWordRepair.colouring JunctionFive.graph source (initial c) scripts centre finish
    rank (fun i _ _ edge => layers_lipschitz i edge) layers_separate

theorem exterior_contract (c : Context) (scripts : Fin 3 → Script) (centre : Palette)
    (finish : ∀ i, PaletteWordRepair.walk (initial c i) (scripts i) 3 = centre)
    (v : Vertex) (small : JunctionFive.sector v < 3) :
    colouring c scripts centre finish v = JunctionFive.exterior c v := by
  rw [show JunctionFive.exterior c v =
    initial c ⟨JunctionFive.sector v,small⟩ (source v).castSucc from
      (initial_boundary c v small).symm]
  exact PaletteWordRepair.boundary_contract JunctionFive.graph source (initial c) scripts
    centre finish rank (fun i _ _ edge => layers_lipschitz i edge) layers_separate
    ⟨JunctionFive.sector v,small⟩ (boundary_rank v small)

end
end FourColor.PaletteJunction
