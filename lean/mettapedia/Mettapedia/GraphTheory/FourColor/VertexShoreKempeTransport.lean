import Mettapedia.GraphTheory.FourColor.FacialHexagonExteriorExchange
import Mettapedia.GraphTheory.FourColor.GoertzelV24VertexSidePrimalKempeTrail
import Mettapedia.GraphTheory.FourColor.GoertzelV24TaitMatchingDecomposition
import Mettapedia.GraphTheory.FourColor.PortTangleKempeHistory

/-! # Actual exterior histories interpreted as shore histories

An edge-incidence exterior and the literal vertex-side port tangle retain
the same original edges. This interpretation preserves full colouring
witnesses. A current maximal exterior component becomes a saturated
physical region of the same shore; its switch commutes with the view.
Hence actual exterior histories transport to port-tangle histories,
including histories whose intermediate boundaries leave a patch relation.
-/

namespace Mettapedia.GraphTheory.FourColor.VertexShoreKempeTransport

open SimpleGraph SimpleGraphDartRotation
open GoertzelV24PortTangleGluing GoertzelV24PortTangleGluing.PortTangle
open GoertzelV24RotationCutDartDecomposition GoertzelV24VertexSidePrimalKempeTrail
open GoertzelV24OpenTangleComposition GoertzelV24OpenTangleComposition.OpenTangleData
open GoertzelV24PortTangleCommonKempeWeb GoertzelV24HexagonPairingTargetAwareBoundary
open GoertzelV24TaitMatchingDecomposition PortTangleKempeHistory
open GoertzelV24FaceOrbitIncidence GoertzelV24FaceDualConnectedness
open GoertzelV24OrbitFaceTwoSided GoertzelV24OrbitFaceCurvatureBulk

noncomputable section
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false

variable {V : Type*} [Fintype V] [DecidableEq V]
  {G : SimpleGraph V} [DecidableRel G.Adj]
  (data : Data G) (keep : V → Prop) (outer : RetainedDart data.toRotationSystem keep)

abbrev ShoreD := InternalDart data.toRotationSystem keep ⊕ BoundaryDart data.toRotationSystem keep

def ambientDart (d : ShoreD data keep) : G.Dart :=
  ((retainedDartEquivInternalSumBoundary data.toRotationSystem keep).symm d).val

def originalEdge (d : ShoreD data keep) : G.edgeSet := data.toRotationSystem.edgeOf (ambientDart data keep d)

theorem originalEdge_alpha (i : InternalDart data.toRotationSystem keep) :
    originalEdge data keep (.inl ((vertexSidePortTangle data keep outer).alpha i)) =
      originalEdge data keep (.inl i) := by
  change data.toRotationSystem.edgeOf (data.toRotationSystem.alpha i.val.val) =
    data.toRotationSystem.edgeOf i.val.val
  exact data.toRotationSystem.edge_alpha _

theorem shore_vertex (d : ShoreD data keep) :
    ((vertexSidePortTangle data keep outer).vert d).val = (ambientDart data keep d).fst := by
  cases d <;> rfl

theorem ambientDart_injective : Function.Injective (ambientDart data keep) := by
  intro d e same
  apply (retainedDartEquivInternalSumBoundary data.toRotationSystem keep).symm.injective
  exact Subtype.ext same

theorem originalEdge_injective_at_vertex {d e : ShoreD data keep}
    (vertex : (vertexSidePortTangle data keep outer).vert d =
      (vertexSidePortTangle data keep outer).vert e)
    (edge : originalEdge data keep d = originalEdge data keep e) : d = e := by
  have source : (ambientDart data keep d).fst = (ambientDart data keep e).fst := by
    rw [← shore_vertex data keep outer d,← shore_vertex data keep outer e]
    exact congrArg Subtype.val vertex
  have ends : s((ambientDart data keep d).fst,(ambientDart data keep d).snd) =
      s((ambientDart data keep e).fst,(ambientDart data keep e).snd) := congrArg Subtype.val edge
  rw [source] at ends
  have target := Sym2.congr_right.mp ends
  apply ambientDart_injective data keep
  apply SimpleGraph.Dart.ext
  exact Prod.ext source target

theorem originalEdge_incident (d : ShoreD data keep) :
    ((vertexSidePortTangle data keep outer).vert d).val ∈ (originalEdge data keep d).val := by
  rw [shore_vertex data keep outer]
  exact Sym2.mem_mk_left _ _

theorem exterior_adjacent {d e : ShoreD data keep}
    (vertex : (vertexSidePortTangle data keep outer).vert d =
      (vertexSidePortTangle data keep outer).vert e)
    (different : originalEdge data keep d ≠ originalEdge data keep e) :
    (FacialHexagonExteriorExchange.exteriorLineGraph G {v | keep v}).Adj
      (originalEdge data keep d) (originalEdge data keep e) := by
  refine ⟨different,((vertexSidePortTangle data keep outer).vert d).val,
    ((vertexSidePortTangle data keep outer).vert d).property,
    originalEdge_incident data keep outer d,?_⟩
  rw [vertex]
  exact originalEdge_incident data keep outer e

abbrev Field := (FacialHexagonExteriorExchange.exteriorLineGraph G {v | keep v}).Coloring (Fin 3)

/-- One common original edge field supplies both halves of every retained
internal edge and the literal colour of each boundary half-edge. -/
def view (C : Field (G := G) keep) : Coloring (vertexSidePortTangle data keep outer) where
  color d := taitColor (C (originalEdge data keep d))
  invariant i := congrArg (fun edge => taitColor (C edge)) (originalEdge_alpha data keep outer i)

theorem view_proper (C : Field (G := G) keep) : IsProper (view data keep outer C) := by
  refine ⟨fun d => taitColor_ne_zero _,?_⟩
  intro d e vertex different
  have edges : originalEdge data keep d ≠ originalEdge data keep e :=
    fun h => different (originalEdge_injective_at_vertex data keep outer vertex h)
  exact taitColor_injective.ne (C.valid (exterior_adjacent data keep outer vertex edges))

/-- Restriction of the supplied original source colouring, without a
palette reindexing or a choice of another field. -/
def sourceView (C : data.toRotationSystem.EdgeColoring Color) :
    Coloring (vertexSidePortTangle data keep outer) where
  color d := C (originalEdge data keep d)
  invariant i := congrArg C (originalEdge_alpha data keep outer i)

theorem sourceView_proper (C : data.toRotationSystem.EdgeColoring Color)
    (proper : data.toRotationSystem.IsTaitEdgeColoring C) :
    IsProper (sourceView data keep outer C) := by
  refine ⟨fun d => proper _,?_⟩
  intro d e sameVertex different
  have edges : originalEdge data keep d ≠ originalEdge data keep e :=
    fun same => different (originalEdge_injective_at_vertex data keep outer sameVertex same)
  apply C.valid
  apply data.toRotationSystem.edgeAdjacencyGraph_adj_of_mem_incidentEdges edges
  · exact data.toRotationSystem.mem_incidentEdges_iff.mpr
      ⟨ambientDart data keep d,rfl,(shore_vertex data keep outer d).symm⟩
  · apply data.toRotationSystem.mem_incidentEdges_iff.mpr
    refine ⟨ambientDart data keep e,rfl,?_⟩
    exact (shore_vertex data keep outer e).symm.trans (congrArg Subtype.val sameVertex).symm

omit keep outer in
/-- Index a supplied nonzero source witness by the same three colours,
retaining its value on every original edge. -/
theorem source_colour_index (C : data.toRotationSystem.EdgeColoring Color)
    (proper : data.toRotationSystem.IsTaitEdgeColoring C) :
    ∃ D : G.EdgeColoring (Fin 3), ∀ e, taitColor (D e) = C e := by
  let index (e : G.edgeSet) := (exists_unique_taitColor_index (C e) (proper e)).choose
  have value (e : G.edgeSet) : taitColor (index e) = C e :=
    (exists_unique_taitColor_index (C e) (proper e)).choose_spec.1
  refine ⟨{ toFun := index, map_rel' := ?_ },value⟩
  intro e f adjacent
  change index e ≠ index f
  intro same
  have different : C e ≠ C f := C.valid (by
    rw [GoertzelV24SimpleGraphTaitBridge.toRotationSystem_edgeAdjacencyGraph_eq_lineGraph data]
    exact adjacent)
  exact different ((value e).symm.trans ((congrArg taitColor same).trans (value f)))

def pairOf (r s : Fin 3) : TaitColorPair :=
  if r = 0 then (if s = 1 then .redBlue else .redPurple) else
  if s = 0 then (if r = 1 then .redBlue else .redPurple) else .bluePurple

private theorem active_pair : ∀ r s : Fin 3, r ≠ s → ∀ x : Fin 3,
    (taitColor x = (pairOf r s).colors.1 ∨ taitColor x = (pairOf r s).colors.2) ↔
      x = r ∨ x = s := by decide +kernel

private theorem swap_pair : ∀ r s : Fin 3, r ≠ s → ∀ x : Fin 3,
    taitColor (Equiv.swap r s x) =
      Color.swap (pairOf r s).colors.1 (pairOf r s).colors.2 (taitColor x) := by decide +kernel

variable (C : Field (G := G) keep) (r s : Fin 3)
  (K : (C.bicoloredSubgraph r s).ConnectedComponent)

def selected (d : ShoreD data keep) : Prop := originalEdge data keep d ∈ C.kempeComponentSet r s K

theorem component_region (different : r ≠ s) :
    KempeRegion (vertexSidePortTangle data keep outer) (view data keep outer C)
      (pairOf r s) (selected data keep C r s K) where
  active d member := by
    apply (active_pair r s different _).mpr
    exact C.mem_bicoloredSet_of_mem_kempeComponentSet member
  alpha_closed i := by
    simp only [selected,originalEdge_alpha data keep outer]
  vertex_closed d e activeD activeE vertex := by
    have ha : C (originalEdge data keep d) = r ∨ C (originalEdge data keep d) = s :=
      (active_pair r s different _).mp activeD
    have hb : C (originalEdge data keep e) = r ∨ C (originalEdge data keep e) = s :=
      (active_pair r s different _).mp activeE
    by_cases same : originalEdge data keep d = originalEdge data keep e
    · simp only [selected,same]
    · have adjacent := exterior_adjacent data keep outer vertex same
      exact ⟨fun h => C.mem_kempeComponentSet_of_adj h adjacent hb,
        fun h => C.mem_kempeComponentSet_of_adj h adjacent.symm ha⟩

/-- The interpretation square commutes on every dart, through one shared
current component and its complete intermediate field. -/
theorem view_switch (different : r ≠ s) :
    view data keep outer (C.swapOnKempeComponent r s K) =
      switchRegion (vertexSidePortTangle data keep outer) (view data keep outer C)
        (pairOf r s) (selected data keep C r s K)
        (component_region data keep outer C r s K different) := by
  apply Coloring.ext'
  funext d
  by_cases member : originalEdge data keep d ∈ C.kempeComponentSet r s K
  · change taitColor (C.swapOnKempeComponent r s K (originalEdge data keep d)) = _
    rw [C.swapOnKempeComponent_apply_of_mem member]
    simpa only [switchRegion,selected,view,ite_eq_left member] using
      swap_pair r s different (C (originalEdge data keep d))
  · change taitColor (C.swapOnKempeComponent r s K (originalEdge data keep d)) = _
    rw [C.swapOnKempeComponent_apply_of_not_mem member]
    simp only [switchRegion,selected,view,ite_eq_right member]

omit r s K in
/-- One actual edge-incidence component move gives a legal physical shore
history, including the harmless equal-colour case. -/
theorem step_history {D : Field (G := G) keep}
    (step : (FacialHexagonExteriorExchange.exteriorLineGraph G {v | keep v}).KempeStep C D) :
    History (vertexSidePortTangle data keep outer) (view data keep outer C) (view data keep outer D) := by
  obtain ⟨r,s,K,rfl⟩ := step
  by_cases same : r = s
  · subst s
    have unchanged : C.swapOnKempeComponent r r K = C := by
      ext e
      by_cases member : e ∈ C.kempeComponentSet r r K
      · rw [C.swapOnKempeComponent_apply_of_mem member]
        simp
      · exact congrArg Fin.val (C.swapOnKempeComponent_apply_of_not_mem member)
    rw [unchanged]
    exact .nil _
  · rw [view_switch data keep outer C r s K same]
    exact .step (.nil _) (pairOf r s) _ (component_region data keep outer C r s K same)

omit r s K C in
/-- Arbitrary exterior histories transport without fixing colour pairs,
component size, or intermediate boundary words. -/
theorem history {C D : Field (G := G) keep}
    (h : Relation.ReflTransGen (FacialHexagonExteriorExchange.exteriorLineGraph G {v | keep v}).KempeStep C D) :
    History (vertexSidePortTangle data keep outer) (view data keep outer C) (view data keep outer D) := by
  induction h with
  | refl => exact .nil _
  | tail previous step ih => exact History.trans _ ih (step_history data keep outer _ step)

omit C r s K in
/-- A pointwise fixed cut has exactly the same ordered port colours, not
merely the same equality pattern or unordered boundary profile. -/
theorem word_fixed (C D : G.EdgeColoring (Fin 3))
    (fixed : ∀ e v, v ∈ e.val → ¬keep v → D e = C e) :
    word (view data keep outer (FacialHexagonExteriorExchange.restrict D {v | keep v})) =
      word (view data keep outer (FacialHexagonExteriorExchange.restrict C {v | keep v})) := by
  funext p
  apply congrArg taitColor
  apply fixed (originalEdge data keep (.inr p)) p.val.val.snd
  · exact Sym2.mem_mk_right _ _
  · exact p.property

omit C r s K in
/-- The marked primal graph is exactly the selected original-edge graph
induced on retained vertices. Thus its connectivity is geometric data of
the very same shore field used by the transported history. -/
theorem primal_graph_eq (C : G.EdgeColoring (Fin 3)) (r s : Fin 3) (different : r ≠ s) :
    vertexSidePrimalKempeGraph data keep outer
      (view data keep outer (FacialHexagonExteriorExchange.restrict C {v | keep v})) (pairOf r s) =
      (CubicTwoColourGraph.graph C r s).induce {v | keep v} := by
  ext x y
  constructor
  · rintro ⟨i,active,ends⟩
    have actual : (CubicTwoColourGraph.graph C r s).Adj i.val.val.fst i.val.val.snd :=
      ⟨i.val.val.adj,(active_pair r s different _).mp active⟩
    rcases ends with ⟨first,second⟩ | ⟨second,first⟩
    · change (CubicTwoColourGraph.graph C r s).Adj x.val y.val
      rw [← congrArg Subtype.val first,← congrArg Subtype.val second]
      exact actual
    · change (CubicTwoColourGraph.graph C r s).Adj x.val y.val
      rw [← congrArg Subtype.val first,← congrArg Subtype.val second]
      exact actual.symm
  · rintro ⟨adj,active⟩
    let i : InternalDart data.toRotationSystem keep :=
      ⟨⟨⟨(x.val,y.val),adj⟩,x.property⟩,y.property⟩
    exact ⟨i,(active_pair r s different _).mpr active,
      Or.inl ⟨Subtype.ext rfl,Subtype.ext rfl⟩⟩

omit C r s K in
/-- The geometric normal form is reached in the same physical shore class.
Its boundary is fixed pointwise. The only excluded geometry is an absorbed
alternating hexagon for the stated pair and marked root. -/
theorem exists_reduced_shore_field
    (twoSided : OrbitFacesTwoSided data.toRotationSystem)
    (dual : (interiorDualGraph (orbitFaceBoundary data.toRotationSystem)
      (Finset.univ : Finset (OrbitFace data.toRotationSystem))).Connected)
    (connected : G.Connected)
    (sphere : OrbitSphericalCubicMapData data.toRotationSystem)
    (cubic : data.toRotationSystem.IsCubic)
    (rotation : VertexRotationCyclic data.toRotationSystem)
    (C : G.EdgeColoring (Fin 3)) (red blue purple : Fin 3)
    (red_blue : red ≠ blue) (red_purple : red ≠ purple) (blue_purple : blue ≠ purple)
    (root : V) :
    ∃ current : G.EdgeColoring (Fin 3),
      History (vertexSidePortTangle data keep outer)
        (view data keep outer (FacialHexagonExteriorExchange.restrict C {v | keep v}))
        (view data keep outer (FacialHexagonExteriorExchange.restrict current {v | keep v})) ∧
      word (view data keep outer (FacialHexagonExteriorExchange.restrict current {v | keep v})) =
        word (view data keep outer (FacialHexagonExteriorExchange.restrict C {v | keep v})) ∧
      ∀ face : Fin 6 → data.toRotationSystem.D,
        (∀ i, data.toRotationSystem.phi (face i) = face (i+1)) →
        Function.Injective (FacialHexagonColourExchange.port data face) →
        (∀ p, keep (FacialHexagonColourExchange.port data face p)) →
        (∀ i, current (FacialHexagonColourExchange.hexEdge data face i) =
          if i.val % 2 = 0 then red else purple) →
        ¬ ∀ p, (FacialHexagonExteriorExchange.keepVertices
          (CubicTwoColourGraph.graph current red blue) {v | keep v}).Reachable
          root (FacialHexagonColourExchange.port data face p) := by
  obtain ⟨current,steps,fixed,reduced⟩ :=
    FacialHexagonExteriorExchange.exists_hexagon_reduced_field data {v | keep v}
      C red blue purple twoSided dual connected sphere cubic rotation red_blue red_purple blue_purple root
  exact ⟨current,history data keep outer steps,word_fixed data keep outer C current fixed,reduced⟩

end
end Mettapedia.GraphTheory.FourColor.VertexShoreKempeTransport
