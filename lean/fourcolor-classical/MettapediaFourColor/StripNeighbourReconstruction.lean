import MettapediaFourColor.StripNeighbourRepair
import MettapediaFourColor.StripSpinePreparation
import MettapediaFourColor.PatchBoundaryGluing

/-!
# Whole-map and joint-path consumers of neighbour release

Complete core stars and one actual exterior colouring reconstruct the
ambient map after the two-switch repair. Any compatible old five-vertex
witness lifts along that exterior history to the reconstructed colouring.
All three omitted source vertices are then coloured by the same witness.
The component conditions remain explicit; automatic selection is open.
-/

namespace FourColor.StripNeighbourReconstruction

open SimpleGraph Color TriangleStripAnchors StripResponseSummary
open Mettapedia.GraphTheory.FourColor.KempeChainCertificate

variable {V : Type*} [Fintype V] [DecidableEq V]
  (G : SimpleGraph V) [DecidableRel G.Adj]
  (read : input0099.graph →g G) (injective : Function.Injective read)
  (covers : ∀ i ∈ StripSpinePreparation.core, ∀ v, G.Adj (read i) v →
    ∃ j, input0099.graph.Adj i j ∧ read j = v)

abbrev Exterior := StripSpinePreparation.restricted G (StripSpinePreparation.exterior G read)
abbrev Joint := StripSpinePreparation.restricted G
  (StripSpinePreparation.exterior G read ∪ StripSpinePreparation.restored G read)
def ports (i : Fin 11) : V := read (port i)

omit [DecidableRel G.Adj] in
theorem exterior_iff (v : V) : v ∈ StripSpinePreparation.exterior G read ↔
    v ∉ read '' (StripSpinePreparation.core : Set (Fin 19)) := by
  simp [StripSpinePreparation.exterior]

include injective in
omit [DecidableRel G.Adj] in
theorem port_live (i : Fin 11) : ports G read i ∈ StripSpinePreparation.exterior G read := by
  rw [exterior_iff]
  rintro ⟨j,hj,same⟩
  have eq := injective same
  have absent : port i ∉ StripSpinePreparation.core :=
    (by decide +kernel : ∀ i : Fin 11, port i ∉ StripSpinePreparation.core) i
  exact absent (eq ▸ hj)

include injective in
omit [DecidableRel G.Adj] in
theorem port_edges (i j : Fin 11) (edge : input0099.graph.Adj (port i) (port j)) :
    (Exterior G read).Adj (ports G read i) (ports G read j) :=
  ⟨port_live G read injective i,port_live G read injective j,read.map_adj edge⟩

include injective covers in
/-- The old path witness can be any proper witness agreeing with the
induction exterior. Reconstruction supplies its compatible joint target. -/
theorem whole_repair (C : (Exterior G read).Coloring Color)
    (initial : ∀ i, C (ports G read i) ∈ StripNeighbourRepair.before i)
    (K : (C.bicoloredSubgraph c1 c0).ConnectedComponent)
    (m1 : ports G read 1 ∈ C.kempeComponentSet c1 c0 K)
    (m3 : ports G read 3 ∈ C.kempeComponentSet c1 c0 K)
    (m6 : ports G read 6 ∈ C.kempeComponentSet c1 c0 K)
    (n8 : ports G read 8 ∉ C.kempeComponentSet c1 c0 K)
    (u w z : V)
    (neighbours : ∀ y, (Exterior G read).Adj (ports G read 2) y →
      y = ports G read 1 ∨ y = ports G read 3 ∨ y = u ∨ y = w ∨ y = z)
    (cu : C u = c1) (cw : C w = c2) (cz : C z = c2)
    (mu : u ∈ C.kempeComponentSet c1 c0 K) :
    ∃ D : (Exterior G read).Coloring Color, ∃ h : History C D, h.length = 2 ∧
      ∃ whole : G.Coloring Color,
        (∀ x ∈ StripSpinePreparation.exterior G read, whole x = D x) ∧
        ∀ old : (Joint G read).Coloring Color,
          (∀ x ∈ StripSpinePreparation.exterior G read, old x = C x) →
          ∃ final : (Joint G read).Coloring Color, Nonempty (History old final) ∧
            ∀ x ∈ StripSpinePreparation.exterior G read ∪ StripSpinePreparation.restored G read,
              final x = whole x := by
  classical
  have guards := StripNeighbourRepair.guards_of_five_neighbours C (ports G read)
    initial K m1 m3 u w z neighbours cu cw cz mu
  obtain ⟨D,h,length,k,agreement⟩ := StripNeighbourRepair.repair C (ports G read) initial K
    m1 m3 m6 n8 (port_edges G read injective) guards.1 guards.2
    (fun _ _ eq => Fin.ext (congrArg (fun t : Fin 19 => t.val) (injective eq)))
  have outside_valid {x y} (hx : x ∉ read '' (StripSpinePreparation.core : Set (Fin 19)))
      (hy : y ∉ read '' (StripSpinePreparation.core : Set (Fin 19))) (edge : G.Adj x y) :
      D x ≠ D y :=
    D.valid ⟨(exterior_iff G read x).mpr hx,(exterior_iff G read y).mpr hy,edge⟩
  have align (a : Fin 19) (ha : a ∉ StripSpinePreparation.core) : k a = D (read a) := by
    have bound : a.val < 11 := by
      by_contra h
      exact ha ((by decide +kernel : ∀ a : Fin 19, 11 ≤ a.val →
        a ∈ StripSpinePreparation.core) a (by omega))
    let i : Fin 11 := ⟨a.val,bound⟩
    have same : port i = a := Fin.ext rfl
    simpa only [ports,same] using agreement i
  obtain ⟨whole,_,outside⟩ := PatchBoundaryGluing.reconstruct read
    (StripSpinePreparation.core : Set (Fin 19)) (fun _ _ _ _ h => injective h)
    (fun a ha ⟨j,hj,eq⟩ => ha (injective eq ▸ hj)) covers k D outside_valid align
  have retain (x) (hx : x ∈ StripSpinePreparation.exterior G read) : whole x = D x :=
    outside x ((exterior_iff G read x).mp hx)
  refine ⟨D,h,length,whole,retain,?_⟩
  intro old hold
  let target : (Joint G read).Coloring Color :=
    .mk (fun x => whole x) (fun edge => whole.valid edge.2.2)
  exact StripSpinePreparation.lift G read injective covers h old target hold retain

end FourColor.StripNeighbourReconstruction
