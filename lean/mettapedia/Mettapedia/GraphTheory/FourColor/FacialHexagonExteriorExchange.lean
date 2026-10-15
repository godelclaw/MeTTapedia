import Mettapedia.GraphTheory.FourColor.FacialHexagonColourExchange

/-! # Facial exchanges in the cut-open exterior

Delete the vertices of a piece while retaining its port edges as distinct
half-edges. Edge incidence in the exterior uses only retained vertices.
An alternating facial hexagon entirely outside the piece is still an actual
maximal Kempe component there. Its switch fixes all port colours.

When one marked exterior component contains the three old hexagon arcs,
the exchange strictly shrinks that exterior component through its original
root. The proof uses the full source only to close the outside strands and
derive their planar matching. The decreasing quantity counts retained
vertices, rather than vertices of the artificially reclosed component.
An eligible hexagon remains a hypothesis; universal occurrence supply is
not asserted.
-/

namespace Mettapedia.GraphTheory.FourColor.FacialHexagonExteriorExchange

open SimpleGraph
open GoertzelV24FaceOrbitIncidence GoertzelV24FaceDualConnectedness
open GoertzelV24OrbitFaceTwoSided GoertzelV24OrbitFaceCurvatureBulk
open SimpleGraphDartRotation
open FacialHexagonColourExchange

noncomputable section
attribute [local instance] Classical.propDecidable

variable {V : Type*} [Fintype V] [DecidableEq V]
  {G : SimpleGraph V} [DecidableRel G.Adj]

set_option backward.isDefEq.respectTransparency false

/-- Removed vertices stay as isolated labels; all edges of the retained
induced graph keep their original endpoints. -/
def keepVertices (H : SimpleGraph V) (retained : Set V) : SimpleGraph V where
  Adj x y := H.Adj x y ∧ x ∈ retained ∧ y ∈ retained
  symm := ⟨by intro x y h; exact ⟨h.1.symm,h.2.2,h.2.1⟩⟩
  loopless := ⟨by intro x h; exact h.1.ne rfl⟩

instance (H : SimpleGraph V) (retained : Set V) :
    DecidableRel (keepVertices H retained).Adj := Classical.decRel _

theorem keep_le (H : SimpleGraph V) (retained : Set V) : keepVertices H retained ≤ H :=
  fun _ _ h => h.1

/-- Cutting away other vertices commutes with the local exchange. -/
theorem keep_splice (outside : SimpleGraph V) (retained : Set V)
    (port : Fin 6 → V) (kept : ∀ p, port p ∈ retained) (mate : Fin 6 → Fin 6) :
    keepVertices (SixPortComponentExchange.splice outside port mate) retained =
      SixPortComponentExchange.splice (keepVertices outside retained) port mate := by
  ext x y
  constructor
  · rintro ⟨edge,hx,hy⟩
    exact edge.elim (fun h => Or.inl ⟨h,hx,hy⟩) Or.inr
  · rintro (edge | ⟨ne,p,edge⟩)
    · exact ⟨Or.inl edge.1,edge.2⟩
    · rcases edge with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · exact ⟨Or.inr ⟨ne,p,Or.inl ⟨rfl,rfl⟩⟩,kept p,kept (mate p)⟩
      · exact ⟨Or.inr ⟨ne,p,Or.inr ⟨rfl,rfl⟩⟩,kept (mate p),kept p⟩

/-- Original edge identifiers meet only at retained vertices. Port edges
are distinct, even if their other endpoints coincide in the removed piece.
Edges entirely in the removed piece are isolated unused labels. -/
def exteriorLineGraph (G : SimpleGraph V) (retained : Set V) : SimpleGraph G.edgeSet where
  Adj e f := e ≠ f ∧ ∃ v ∈ retained, v ∈ e.val ∧ v ∈ f.val
  symm := ⟨by
    rintro e f ⟨ne,v,hv,he,hf⟩
    exact ⟨ne.symm,v,hv,hf,he⟩⟩
  loopless := ⟨by intro e h; exact h.1 rfl⟩

theorem exterior_le (retained : Set V) : exteriorLineGraph G retained ≤ G.lineGraph := by
  rintro e f ⟨ne,v,_,he,hf⟩
  exact lineGraph_adj_iff_exists.mpr ⟨ne,v,he,hf⟩

def restrict (C : G.EdgeColoring (Fin 3)) (retained : Set V) :
    (exteriorLineGraph G retained).Coloring (Fin 3) := C.comp (.ofLE (exterior_le retained))

@[simp] theorem restrict_apply (C : G.EdgeColoring (Fin 3)) (retained : Set V) (e : G.edgeSet) :
    restrict C retained e = C e := rfl

variable (data : Data G) (center : Fin 6 → data.toRotationSystem.D)
  (step : ∀ i, data.toRotationSystem.phi (center i) = center (i+1))
  (retained : Set V) (kept : ∀ p, port data center p ∈ retained)

include step kept

theorem hex_adjacent_exterior (injective : Function.Injective (port data center)) (i : Fin 6) :
    (exteriorLineGraph G retained).Adj (hexEdge data center i) (hexEdge data center (i+1)) := by
  refine ⟨(hex_adjacent data center step injective i).ne,
    port data center (i+1),kept (i+1),?_,?_⟩
  · change port data center (i+1) ∈ (center i).edge
    rw [FacialSixPortPlanarity.center_edge data center step i]
    exact Sym2.mem_mk_right _ _
  · change port data center (i+1) ∈ (center (i+1)).edge
    rw [FacialSixPortPlanarity.center_edge data center step (i+1)]
    exact Sym2.mem_mk_left _ _

theorem hex_chain_exterior (injective : Function.Injective (port data center)) :
    (hexChain data center).IsChain (exteriorLineGraph G retained).Adj := by
  have base : (List.finRange 6).IsChain (fun i j : Fin 6 => j = i+1) := by decide +kernel
  exact List.isChain_map_of_isChain (hexEdge data center)
    (fun i j h => by rw [h]; exact hex_adjacent_exterior data center step retained kept injective i) base

variable (C : G.EdgeColoring (Fin 3)) (red blue purple : Fin 3)
  (pattern : ∀ i, C (hexEdge data center i) = if i.val % 2 = 0 then red else purple)

include pattern

/-- The full-source hexagon transposition is also one actual maximal
component switch of the cut-open exterior. -/
theorem exterior_flip (injective : Function.Injective (port data center))
    (next : G.EdgeColoring (Fin 3))
    (formula : ∀ e, next e = if e ∈ hexChain data center then Equiv.swap red purple (C e) else C e) :
    (exteriorLineGraph G retained).KempeStep (restrict C retained) (restrict next retained) := by
  let D := restrict C retained
  have active : ∀ e ∈ hexChain data center, D e = red ∨ D e = purple := by
    intro e he
    obtain ⟨i,rfl⟩ := (mem_hexChain data center e).mp he
    exact hex_active data center C red purple pattern i
  have saturated : ∀ e ∈ hexChain data center, ∀ f,
      (exteriorLineGraph G retained).Adj e f → (D f = red ∨ D f = purple) →
        f ∈ hexChain data center := by
    intro e he f adj hf
    exact hexChain_saturated data center step C red purple pattern injective e he f
      (exterior_le retained adj) hf
  have rootActive : D (hexEdge data center 0) = red ∨ D (hexEdge data center 0) = purple :=
    hex_active data center C red purple pattern 0
  let K := (D.bicoloredSubgraph red purple).connectedComponentMk ⟨hexEdge data center 0,rootActive⟩
  refine ⟨red,purple,K,?_⟩
  apply DFunLike.ext
  intro e
  have actual := D.swap_apply_of_chain red purple K (hexChain data center)
    (hex_chain_exterior data center step retained kept injective) active saturated
    ((mem_hexChain data center _).mpr ⟨0,rfl⟩) (D.mem_kempeComponentSet_self rootActive) e
  change next e = _
  rw [actual]
  have value : D e = C e := rfl
  rw [value]
  by_cases member : e ∈ hexChain data center
  · simpa only [ite_eq_left member] using formula e
  · simpa only [ite_eq_right member] using formula e

omit pattern in
/-- Every edge incident with the removed piece, including every port edge,
retains its original colour. -/
theorem boundary_fixed (next : G.EdgeColoring (Fin 3))
    (formula : ∀ e, next e = if e ∈ hexChain data center then Equiv.swap red purple (C e) else C e)
    (e : G.edgeSet) (v : V) (incident : v ∈ e.val) (removed : v ∉ retained) : next e = C e := by
  have notHex : e ∉ hexChain data center := by
    intro member
    obtain ⟨i,rfl⟩ := (mem_hexChain data center e).mp member
    change v ∈ (center i).edge at incident
    rw [FacialSixPortPlanarity.center_edge data center step i] at incident
    rcases (Sym2.mem_iff.mp incident) with h | h
    · exact removed (h ▸ kept i)
    · exact removed (h ▸ kept (i+1))
  rw [formula,ite_eq_right notHex]

/-- An actual boundary-neutral exterior exchange with strict decrease of
the marked retained vertex component. No bound on graph or path size and
no selected outside matching occurs in the hypotheses. -/
theorem exterior_exchange
    (twoSided : OrbitFacesTwoSided data.toRotationSystem)
    (dual : (interiorDualGraph (orbitFaceBoundary data.toRotationSystem)
      (Finset.univ : Finset (OrbitFace data.toRotationSystem))).Connected)
    (connected : G.Connected) (sphere : OrbitSphericalCubicMapData data.toRotationSystem)
    (cubic : data.toRotationSystem.IsCubic)
    (rotation : VertexRotationCyclic data.toRotationSystem)
    (injective : Function.Injective (port data center))
    (red_blue : red ≠ blue) (red_purple : red ≠ purple) (blue_purple : blue ≠ purple)
    (oldConnected : ∀ p q,
      (keepVertices (CubicTwoColourGraph.graph C red blue) retained).Reachable
        (port data center p) (port data center q))
    (root : V) (rootReach :
      (keepVertices (CubicTwoColourGraph.graph C red blue) retained).Reachable
        (port data center 0) root) :
    ∃ next : G.EdgeColoring (Fin 3), G.EdgeKempeStep C next ∧
      (exteriorLineGraph G retained).KempeStep (restrict C retained) (restrict next retained) ∧
      (∀ e v, v ∈ e.val → v ∉ retained → next e = C e) ∧
      {x | (keepVertices (CubicTwoColourGraph.graph next red blue) retained).Reachable root x} ⊂
        {x | (keepVertices (CubicTwoColourGraph.graph C red blue) retained).Reachable root x} ∧
      {x | (keepVertices (CubicTwoColourGraph.graph next red blue) retained).Reachable root x}.ncard <
        {x | (keepVertices (CubicTwoColourGraph.graph C red blue) retained).Reachable root x}.ncard := by
  obtain ⟨mate,inv,moved,links⟩ := matching_exists data center step C red blue purple pattern
    (cubic_degrees data cubic) injective red_blue
  let F := outside data center C red blue
  let J := keepVertices F retained
  have incl : F ≤ G := (TwoRegularMatchingCut.cut_le _ _ _).trans (CubicTwoColourGraph.le_graph C red blue)
  have avoids := outside_avoids data center step C red blue purple pattern red_purple blue_purple
  have planar := FacialSixPortPlanarity.outside_matching_noncrossing data center step F incl avoids
    twoSided dual connected sphere cubic rotation injective mate inv links
  have oldGraph : keepVertices (CubicTwoColourGraph.graph C red blue) retained =
      SixPortComponentExchange.splice J (port data center) HexagonExcursionExchange.before :=
    (congrArg (fun H => keepVertices H retained)
      (restore_before data center step C red blue purple pattern)).symm.trans
        (keep_splice F retained (port data center) kept HexagonExcursionExchange.before)
  obtain ⟨next,move,formula⟩ := exists_actual_hex_flip data center step C red purple pattern injective
  have newGraph : keepVertices (CubicTwoColourGraph.graph next red blue) retained =
      SixPortComponentExchange.splice J (port data center) HexagonExcursionExchange.after :=
    (congrArg (fun H => keepVertices H retained)
      (graph_after data center step C red blue purple pattern next formula red_purple blue_purple)).trans
        (keep_splice F retained (port data center) kept HexagonExcursionExchange.after)
  have strict := SixPortComponentExchange.subexterior_component_strictly_shrinks
    F J (keep_le F retained) (port data center) mate links ⟨inv,moved,planar⟩
      (by rwa [← oldGraph]) root (by rwa [← oldGraph])
  rw [← newGraph,← oldGraph] at strict
  exact ⟨next,move,exterior_flip data center step retained kept C red purple pattern injective next formula,
    boundary_fixed data center step retained kept C red purple next formula,strict,Set.ncard_lt_ncard strict⟩

omit step kept pattern in
/-- A geometric minimum is independently available in the actual exterior
history fibre. Its definition mentions neither finishing nor a favourable
exchange. Histories may leave the smaller-path domain before returning. -/
theorem exists_geometric_minimum (root : V) :
    ∃ current : G.EdgeColoring (Fin 3),
      Relation.ReflTransGen (exteriorLineGraph G retained).KempeStep
        (restrict C retained) (restrict current retained) ∧
      (∀ e v, v ∈ e.val → v ∉ retained → current e = C e) ∧
      ∀ next : G.EdgeColoring (Fin 3),
        Relation.ReflTransGen (exteriorLineGraph G retained).KempeStep
          (restrict C retained) (restrict next retained) →
        (∀ e v, v ∈ e.val → v ∉ retained → next e = C e) →
        {x | (keepVertices (CubicTwoColourGraph.graph current red blue) retained).Reachable root x}.ncard ≤
          {x | (keepVertices (CubicTwoColourGraph.graph next red blue) retained).Reachable root x}.ncard := by
  let score (field : G.EdgeColoring (Fin 3)) :=
    {x | (keepVertices (CubicTwoColourGraph.graph field red blue) retained).Reachable root x}.ncard
  let admitted (field : G.EdgeColoring (Fin 3)) :=
    Relation.ReflTransGen (exteriorLineGraph G retained).KempeStep
      (restrict C retained) (restrict field retained) ∧
      ∀ e v, v ∈ e.val → v ∉ retained → field e = C e
  have inhabited : ∃ n : Nat, ∃ field : G.EdgeColoring (Fin 3), admitted field ∧ score field = n :=
    ⟨score C,C,⟨Relation.ReflTransGen.refl,fun _ _ _ _ => rfl⟩,rfl⟩
  obtain ⟨current,hcurrent,same⟩ := Nat.find_spec inhabited
  refine ⟨current,hcurrent.1,hcurrent.2,?_⟩
  intro next history fixed
  change score current ≤ score next
  rw [same]
  exact Nat.find_min' inhabited ⟨next,⟨history,fixed⟩,rfl⟩

omit step kept pattern in
/-- Every full-source field has a boundary-fixed exterior history to a
field with no absorbed red/purple facial hexagon on the selected red/blue root component.
The witness is supplied by geometric minimization in the physical fibre.
This is a normal form, not a successful rim-colouring assertion. -/
theorem exists_hexagon_reduced_field
    (twoSided : OrbitFacesTwoSided data.toRotationSystem)
    (dual : (interiorDualGraph (orbitFaceBoundary data.toRotationSystem)
      (Finset.univ : Finset (OrbitFace data.toRotationSystem))).Connected)
    (connected : G.Connected) (sphere : OrbitSphericalCubicMapData data.toRotationSystem)
    (cubic : data.toRotationSystem.IsCubic)
    (rotation : VertexRotationCyclic data.toRotationSystem)
    (red_blue : red ≠ blue) (red_purple : red ≠ purple) (blue_purple : blue ≠ purple)
    (root : V) :
    ∃ current : G.EdgeColoring (Fin 3),
      Relation.ReflTransGen (exteriorLineGraph G retained).KempeStep
        (restrict C retained) (restrict current retained) ∧
      (∀ e v, v ∈ e.val → v ∉ retained → current e = C e) ∧
      ∀ face : Fin 6 → data.toRotationSystem.D,
        (∀ i, data.toRotationSystem.phi (face i) = face (i+1)) →
        Function.Injective (port data face) →
        (∀ p, port data face p ∈ retained) →
        (∀ i, current (hexEdge data face i) = if i.val % 2 = 0 then red else purple) →
        ¬ ∀ p, (keepVertices (CubicTwoColourGraph.graph current red blue) retained).Reachable
          root (port data face p) := by
  obtain ⟨current,history,fixed,minimum⟩ := exists_geometric_minimum retained C red blue root
  refine ⟨current,history,fixed,?_⟩
  intro face facial injective kept pattern absorbed
  have oldConnected : ∀ p q,
      (keepVertices (CubicTwoColourGraph.graph current red blue) retained).Reachable
        (port data face p) (port data face q) :=
    fun p q => (absorbed p).symm.trans (absorbed q)
  obtain ⟨next,_fullStep,exteriorStep,unchanged,_strict,decrease⟩ :=
    exterior_exchange data face facial retained kept current red blue purple pattern
      twoSided dual connected sphere cubic rotation injective red_blue red_purple blue_purple
      oldConnected root (absorbed 0).symm
  have nextHistory := history.tail exteriorStep
  have nextFixed : ∀ e v, v ∈ e.val → v ∉ retained → next e = C e :=
    fun e v hv hr => (unchanged e v hv hr).trans (fixed e v hv hr)
  exact Nat.not_lt_of_ge (minimum next nextHistory nextFixed) decrease

end
end Mettapedia.GraphTheory.FourColor.FacialHexagonExteriorExchange
