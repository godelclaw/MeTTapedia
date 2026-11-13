import MettapediaFourColor.PaletteBoundaryInterpolation

/-!
# Simultaneous palette repair with geometrically disjoint supports

Any number of boundary regions may prescribe different permutations of
one common source three-colouring. Pairwise graph distance eight separates
their four-layer interpolation supports, including all edges between them.
One complete field therefore meets every prescription simultaneously.

The common source field and the actual separation are explicit inputs.
No assertion is made that an arbitrary odd-degree spherical core supplies
either input, or that overlapping supports may be chosen independently.
-/
namespace FourColor.SeparatedPaletteRepair
open TriangularColourFlux SimpleGraph
open JunctionStripPatterns (Phase permutation)
open PaletteBoundaryInterpolation
noncomputable section
attribute [local instance] Classical.propDecidable

variable {V I : Type*} (G : SimpleGraph V) (connected : G.Connected)
  (regions : I → Finset V) (nonempty : ∀ i, (regions i).Nonempty)
  (apart : ∀ i j, i ≠ j → ∀ a ∈ regions i, ∀ b ∈ regions j, 8 ≤ G.dist a b)

def near (i : I) (v : V) : Prop := distance G (regions i) (nonempty i) v < 4

include connected apart in
theorem different_supports {i j : I} (different : i ≠ j) {v w : V}
    (left : near G regions nonempty i v) (right : near G regions nonempty j w) :
    ¬G.Adj v w ∧ v ≠ w := by
  obtain ⟨a,ha,da⟩ := distance_realized G (regions i) (nonempty i) v
  obtain ⟨b,hb,db⟩ := distance_realized G (regions j) (nonempty j) w
  have separation := apart i j different a ha b hb
  have av := connected.dist_triangle (u := a) (v := v) (w := b)
  have vwb := connected.dist_triangle (u := v) (v := w) (w := b)
  have bw : G.dist w b = G.dist b w := G.dist_comm
  unfold near at left right
  constructor
  · intro edge
    have one : G.dist v w=1 := dist_eq_one_iff_adj.mpr edge
    omega
  · intro same
    subst w
    have zero : G.dist v v=0 := G.dist_self
    omega

include connected apart in
theorem unique_near {i j : I} {v : V}
    (left : near G regions nonempty i v) (right : near G regions nonempty j v) : i=j := by
  by_contra different
  exact (different_supports G connected regions nonempty apart different left right).2 rfl

variable (source : G.Coloring Hue) (palettes : I → Phase)

def field (v : V) : Colour :=
  if h : ∃ i, near G regions nonempty i v then
    path (palettes h.choose) (distance G (regions h.choose) (nonempty h.choose) v)
      (source v).castSucc
  else (source v).castSucc

include connected apart in
theorem field_at {i : I} {v : V} (close : near G regions nonempty i v) :
    field G regions nonempty source palettes v =
      PaletteBoundaryInterpolation.colouring G connected source (palettes i)
        (regions i) (nonempty i) v := by
  have found : ∃ j, near G regions nonempty j v := ⟨i,close⟩
  have chosen : found.choose=i :=
    unique_near G connected regions nonempty apart found.choose_spec close
  unfold field
  rw [dite_eq_left found]
  simp only [chosen]
  change path (palettes i) (distance G (regions i) (nonempty i) v) _ =
    path (palettes i) (min 4 (distance G (regions i) (nonempty i) v)) _
  rw [Nat.min_eq_right (by exact Nat.le_of_lt close)]

theorem field_far {v : V} (far : ¬∃ i, near G regions nonempty i v) :
    field G regions nonempty source palettes v = (source v).castSucc := by
  simp only [field,dite_eq_right far]

include connected apart in
private theorem one_edge {v w : V} (edge : G.Adj v w) {i : I}
    (close : near G regions nonempty i v) :
    field G regions nonempty source palettes v ≠ field G regions nonempty source palettes w := by
  rw [field_at G connected regions nonempty apart source palettes close]
  by_cases found : ∃ j, near G regions nonempty j w
  · obtain ⟨j,right⟩ := found
    have same : i=j := by
      by_contra different
      exact (different_supports G connected regions nonempty apart different close right).1 edge
    subst j
    rw [field_at G connected regions nonempty apart source palettes right]
    exact (PaletteBoundaryInterpolation.colouring G connected source (palettes i)
      (regions i) (nonempty i)).valid edge
  · rw [field_far G regions nonempty source palettes found]
    have far : 4 ≤ distance G (regions i) (nonempty i) w := by
      by_contra small
      exact found ⟨i,by unfold near; omega⟩
    rw [← unchanged_far G connected source (palettes i) (regions i) (nonempty i) far]
    exact (PaletteBoundaryInterpolation.colouring G connected source (palettes i)
      (regions i) (nonempty i)).valid edge

def colouring : G.Coloring Colour := .mk (field G regions nonempty source palettes) (by
  intro v w edge
  by_cases left : ∃ i, near G regions nonempty i v
  · obtain ⟨i,close⟩ := left
    exact one_edge G connected regions nonempty apart source palettes edge close
  · by_cases right : ∃ i, near G regions nonempty i w
    · obtain ⟨i,close⟩ := right
      exact (one_edge G connected regions nonempty apart source palettes edge.symm close).symm
    · rw [field_far G regions nonempty source palettes left,
        field_far G regions nonempty source palettes right]
      exact fun same => source.valid edge
        (Fin.ext (congrArg (fun a : Colour => a.val) same)))

/-- All domains consume the same complete source and the same final field. -/
theorem boundary_contract (i : I) {v : V} (member : v ∈ regions i) :
    colouring G connected regions nonempty apart source palettes v =
      (permutation (palettes i) (source v)).castSucc := by
  have close : near G regions nonempty i v := by
    unfold near
    rw [distance_zero G (regions i) (nonempty i) member]
    omega
  change field G regions nonempty source palettes v = _
  rw [field_at G connected regions nonempty apart source palettes close]
  exact PaletteBoundaryInterpolation.boundary_contract G connected source (palettes i)
    (regions i) (nonempty i) member

end
end FourColor.SeparatedPaletteRepair
