import Mettapedia.GraphTheory.FourColor.GoertzelV24MinimalDualTriangleClassification
import Mettapedia.GraphTheory.FourColor.GoertzelV24CyclicFiveFaceIntersections

/-! # Dual triangles under explicit cyclic-five source hypotheses

The existing dual-cycle separator and singleton-cut proofs apply to every
spherical cubic cyclically five-edge-connected source. This interface
uses those hypotheses directly. No minimal counterexample or noncolouring
assumption is supplied to a coloured native source.
-/
namespace Mettapedia.GraphTheory.FourColor.CyclicFiveDualTriangle

open _root_.SimpleGraph SimpleGraphDartRotation
open GoertzelV24DualPathTransversal GoertzelV24FaceDualConnectedness
open GoertzelV24FaceOrbitIncidence GoertzelV24TwoEdgeCutMinimality
open GoertzelV24CubicSmallBoundaryCycle GoertzelV24OrbitFaceCurvatureBulk
open GoertzelV24OrbitFaceTwoSided GoertzelV24MinimalDualTriangleClassification
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
variable {V : Type*} [Fintype V] [DecidableEq V]
  {G : SimpleGraph V} [DecidableRel G.Adj]
local instance dualTriangleEdgeDecidableEq : DecidableEq G.edgeSet := Subtype.instDecidableEq

private theorem primal (data : Data G) (connected : G.Connected) :
    (rotationPrimalGraph data.toRotationSystem).Connected := by
  rwa [GoertzelV24SimpleGraphFaceDualConnectedness.rotationPrimalGraph_toRotationSystem_eq]

abbrev unique (data : Data G) (cyclic : CyclicallyFiveEdgeConnected G)
    (sphere : OrbitSphericalCubicMapData data.toRotationSystem)
    (two : OrbitFacesTwoSided data.toRotationSystem) (connected : G.Connected)
    (rotation : VertexRotationCyclic data.toRotationSystem) :=
  GoertzelV24CyclicFiveFaceIntersections.pairwiseUniqueSharedInteriorEdges_of_cyclicallyFiveEdgeConnected
    data two connected sphere rotation cyclic

theorem exists_singleton_primalCut_of_dual_triangle
    (graphData : Data G)
    (hregular : G.IsRegularOfDegree 3) (hcyclic : CyclicallyFiveEdgeConnected G)
    (sphere : OrbitSphericalCubicMapData graphData.toRotationSystem)
    (two : OrbitFacesTwoSided graphData.toRotationSystem)
    (hconnected : G.Connected) (rotation : VertexRotationCyclic graphData.toRotationSystem)
    {first second third : AmbientFace
      (Finset.univ : Finset (OrbitFace graphData.toRotationSystem))}
    (hfirstSecond : (interiorDualGraph
      (orbitFaceBoundary graphData.toRotationSystem)
      (Finset.univ : Finset
        (OrbitFace graphData.toRotationSystem))).Adj first second)
    (hsecondThird : (interiorDualGraph
      (orbitFaceBoundary graphData.toRotationSystem)
      (Finset.univ : Finset
        (OrbitFace graphData.toRotationSystem))).Adj second third)
    (hthirdFirst : (interiorDualGraph
      (orbitFaceBoundary graphData.toRotationSystem)
      (Finset.univ : Finset
        (OrbitFace graphData.toRotationSystem))).Adj third first) :
    let walk := dualTriangleWalk graphData hfirstSecond hsecondThird hthirdFirst
    let removed := dualWalkCrossingEdges
      (orbitFaceBoundary graphData.toRotationSystem)
      (Finset.univ : Finset (OrbitFace graphData.toRotationSystem))
      (unique graphData hcyclic sphere two hconnected rotation) walk
    ∃ component :
        (G.deleteEdges
          (GoertzelV24DualCycleSeparator.dualWalkPrimalCut graphData
            (unique graphData hcyclic sphere two hconnected rotation) walk)
          ).ConnectedComponent,
      Nat.card {vertex : V // vertex ∈ component.supp} = 1 ∧
        crossingEdgeFinset G (fun vertex => vertex ∈ component.supp) =
          removed := by
  dsimp only
  have hwalkCycle := dualTriangleWalk_isCycle graphData
    hfirstSecond hsecondThird hthirdFirst
  have hdelete :
      ¬ (G.deleteEdges
        (GoertzelV24DualCycleSeparator.dualWalkPrimalCut graphData
          (unique graphData hcyclic sphere two hconnected rotation)
          (dualTriangleWalk graphData hfirstSecond hsecondThird hthirdFirst))).Connected := by
    exact
      GoertzelV24DualCycleSeparator.not_connected_deleteEdges_dualWalkPrimalCut_of_isCycle
        graphData two
        (orbitFaceInteriorDual_connected graphData.toRotationSystem
          sphere.cubic (primal graphData hconnected)
          rotation)
        hconnected sphere
        (unique graphData hcyclic sphere two hconnected rotation)
        (dualTriangleWalk graphData hfirstSecond hsecondThird hthirdFirst)
        hwalkCycle
  exact
    GoertzelV24DualCycleSeparator.exists_primalCut_component_card_eq_one_and_boundary_eq_of_isCycle_of_length_eq_three
      graphData (fun v => (degree_instance_independent v _ _).trans (hregular v)) hconnected hcyclic
      (unique graphData hcyclic sphere two hconnected rotation)
      (dualTriangleWalk graphData hfirstSecond hsecondThird hthirdFirst)
      hwalkCycle (dualTriangleWalk_length graphData
        hfirstSecond hsecondThird hthirdFirst) hdelete

theorem exists_vertex_mem_all_crossed_edges_of_dual_triangle
    (graphData : Data G)
    (hregular : G.IsRegularOfDegree 3) (hcyclic : CyclicallyFiveEdgeConnected G)
    (sphere : OrbitSphericalCubicMapData graphData.toRotationSystem)
    (two : OrbitFacesTwoSided graphData.toRotationSystem)
    (hconnected : G.Connected) (rotation : VertexRotationCyclic graphData.toRotationSystem)
    {first second third : AmbientFace
      (Finset.univ : Finset (OrbitFace graphData.toRotationSystem))}
    (hfirstSecond : (interiorDualGraph
      (orbitFaceBoundary graphData.toRotationSystem)
      (Finset.univ : Finset
        (OrbitFace graphData.toRotationSystem))).Adj first second)
    (hsecondThird : (interiorDualGraph
      (orbitFaceBoundary graphData.toRotationSystem)
      (Finset.univ : Finset
        (OrbitFace graphData.toRotationSystem))).Adj second third)
    (hthirdFirst : (interiorDualGraph
      (orbitFaceBoundary graphData.toRotationSystem)
      (Finset.univ : Finset
        (OrbitFace graphData.toRotationSystem))).Adj third first) :
    let walk := dualTriangleWalk graphData hfirstSecond hsecondThird hthirdFirst
    let removed := dualWalkCrossingEdges
      (orbitFaceBoundary graphData.toRotationSystem)
      (Finset.univ : Finset (OrbitFace graphData.toRotationSystem))
      (unique graphData hcyclic sphere two hconnected rotation) walk
    ∃ vertex : V, ∀ edge ∈ removed, vertex ∈ edge.1 := by
  dsimp only
  rcases exists_singleton_primalCut_of_dual_triangle graphData hregular hcyclic sphere two hconnected rotation
      hfirstSecond hsecondThird hthirdFirst with
    ⟨component, hcard, hboundary⟩
  let vertex : V := component.nonempty_supp.choose
  have hvertex : vertex ∈ component.supp :=
    component.nonempty_supp.choose_spec
  have hsubsingleton :
      Subsingleton {candidate : V // candidate ∈ component.supp} :=
    (Nat.card_eq_one_iff_unique.mp hcard).1
  refine ⟨vertex, ?_⟩
  intro edge hedge
  have hcrossing : edge ∈
      crossingEdgeFinset G (fun candidate => candidate ∈ component.supp) := by
    rw [hboundary]
    exact hedge
  rcases (mem_crossingEdgeFinset_iff
      (fun candidate => candidate ∈ component.supp) edge).1 hcrossing with
    ⟨inside, outside, hinsideEdge, _houtsideEdge, hinside, _houtside⟩
  have heq : inside = vertex :=
    congrArg Subtype.val
      (hsubsingleton.elim ⟨inside, hinside⟩ ⟨vertex, hvertex⟩)
  simpa only [heq] using hinsideEdge

theorem exists_vertex_mem_three_shared_edges_of_dual_triangle
    (graphData : Data G)
    (hregular : G.IsRegularOfDegree 3) (hcyclic : CyclicallyFiveEdgeConnected G)
    (sphere : OrbitSphericalCubicMapData graphData.toRotationSystem)
    (two : OrbitFacesTwoSided graphData.toRotationSystem)
    (hconnected : G.Connected) (rotation : VertexRotationCyclic graphData.toRotationSystem)
    {first second third : AmbientFace
      (Finset.univ : Finset (OrbitFace graphData.toRotationSystem))}
    (hfirstSecond : (interiorDualGraph
      (orbitFaceBoundary graphData.toRotationSystem)
      (Finset.univ : Finset
        (OrbitFace graphData.toRotationSystem))).Adj first second)
    (hsecondThird : (interiorDualGraph
      (orbitFaceBoundary graphData.toRotationSystem)
      (Finset.univ : Finset
        (OrbitFace graphData.toRotationSystem))).Adj second third)
    (hthirdFirst : (interiorDualGraph
      (orbitFaceBoundary graphData.toRotationSystem)
      (Finset.univ : Finset
        (OrbitFace graphData.toRotationSystem))).Adj third first) :
    let allFaces : Finset (OrbitFace graphData.toRotationSystem) := Finset.univ
    let hunique := unique graphData hcyclic sphere two hconnected rotation
    let firstSecondEdge := sharedInteriorEdgeOfAdjOfPairwiseUnique
      (orbitFaceBoundary graphData.toRotationSystem) allFaces hunique hfirstSecond
    let secondThirdEdge := sharedInteriorEdgeOfAdjOfPairwiseUnique
      (orbitFaceBoundary graphData.toRotationSystem) allFaces hunique hsecondThird
    let thirdFirstEdge := sharedInteriorEdgeOfAdjOfPairwiseUnique
      (orbitFaceBoundary graphData.toRotationSystem) allFaces hunique hthirdFirst
    ∃ vertex : V,
      vertex ∈ firstSecondEdge.1 ∧
        vertex ∈ secondThirdEdge.1 ∧ vertex ∈ thirdFirstEdge.1 := by
  dsimp only
  let allFaces : Finset (OrbitFace graphData.toRotationSystem) := Finset.univ
  let hunique := unique graphData hcyclic sphere two hconnected rotation
  let walk := dualTriangleWalk graphData hfirstSecond hsecondThird hthirdFirst
  let removed := dualWalkCrossingEdges
    (orbitFaceBoundary graphData.toRotationSystem) allFaces hunique walk
  rcases exists_vertex_mem_all_crossed_edges_of_dual_triangle graphData hregular hcyclic sphere two hconnected rotation
      hfirstSecond hsecondThird hthirdFirst with ⟨vertex, hvertex⟩
  have hcrossing (step : Fin walk.length) :
      dualWalkCrossingEdge (orbitFaceBoundary graphData.toRotationSystem)
        allFaces hunique walk step ∈ removed := by
    exact (mem_dualWalkCrossingEdges_iff
      (orbitFaceBoundary graphData.toRotationSystem) allFaces hunique walk _).2
        ⟨step, rfl⟩
  have hzero := hvertex _ (hcrossing ⟨0, by simp [walk]⟩)
  have hone := hvertex _ (hcrossing ⟨1, by simp [walk]⟩)
  have htwo := hvertex _ (hcrossing ⟨2, by simp [walk]⟩)
  refine ⟨vertex, ?_, ?_, ?_⟩
  · simpa [walk, allFaces, hunique, dualTriangleWalk,
      dualWalkCrossingEdge] using hzero
  · simpa [walk, allFaces, hunique, dualTriangleWalk,
      dualWalkCrossingEdge] using hone
  · simpa [walk, allFaces, hunique, dualTriangleWalk,
      dualWalkCrossingEdge] using htwo

/-- Literal shared edges around any facial-dual triangle meet at one
actual primal vertex under explicit spherical cyclic-five hypotheses. -/
theorem common_vertex
    (data : Data G) (regular : G.IsRegularOfDegree 3)
    (cyclic : CyclicallyFiveEdgeConnected G)
    (sphere : OrbitSphericalCubicMapData data.toRotationSystem)
    (two : OrbitFacesTwoSided data.toRotationSystem) (connected : G.Connected)
    (rotation : VertexRotationCyclic data.toRotationSystem)
    (f g h : OrbitFace data.toRotationSystem) (fg : f≠g) (gh : g≠h) (hf : h≠f)
    (a b c : G.edgeSet)
    (af : a∈orbitFaceBoundary data.toRotationSystem f)
    (ag : a∈orbitFaceBoundary data.toRotationSystem g)
    (bg : b∈orbitFaceBoundary data.toRotationSystem g)
    (bh : b∈orbitFaceBoundary data.toRotationSystem h)
    (ch : c∈orbitFaceBoundary data.toRotationSystem h)
    (cf : c∈orbitFaceBoundary data.toRotationSystem f) :
    ∃ v : V, v∈a.val ∧ v∈b.val ∧ v∈c.val := by
  let boundary := orbitFaceBoundary data.toRotationSystem
  let allFaces : Finset (OrbitFace data.toRotationSystem) := Finset.univ
  let first : AmbientFace allFaces := ⟨f,Finset.mem_univ _⟩
  let second : AmbientFace allFaces := ⟨g,Finset.mem_univ _⟩
  let third : AmbientFace allFaces := ⟨h,Finset.mem_univ _⟩
  let uniq := unique data cyclic sphere two connected rotation
  have adj (x y : AmbientFace allFaces) (e : G.edgeSet)
      (ne : x.val≠y.val) (left : e∈boundary x.val) (right : e∈boundary y.val) :
      (interiorDualGraph boundary allFaces).Adj x y :=
    interiorDualGraph_adj_of_mem_faceBoundary_of_mem_faceBoundary_of_ne_of_count_le_two
      boundary allFaces (orbitFace_incidence_le_two data.toRotationSystem) ne left right
  have shared (x y : AmbientFace allFaces) (e : G.edgeSet)
      (ne : x.val≠y.val) (left : e∈boundary x.val) (right : e∈boundary y.val)
      (joined : (interiorDualGraph boundary allFaces).Adj x y) :
      sharedInteriorEdgeOfAdjOfPairwiseUnique boundary allFaces uniq joined=e := by
    apply sharedInteriorEdgeOfAdjOfPairwiseUnique_eq_of_mem_sharedInteriorEdges
    apply (mem_sharedInteriorEdges_iff boundary allFaces).mpr
    refine ⟨(mem_interiorEdgeSupport_iff boundary allFaces).mpr ⟨?_,?_⟩,left,right⟩
    · exact Finset.mem_biUnion.mpr ⟨x.val,x.property,left⟩
    · exact totalIncidenceCount_eq_two_of_mem_faceBoundary_of_mem_faceBoundary_of_ne
        boundary allFaces (orbitFace_incidence_le_two data.toRotationSystem)
        x.property y.property ne left right
  let ab := adj first second a fg af ag
  let bc := adj second third b gh bg bh
  let ca := adj third first c hf ch cf
  obtain ⟨v,va,vb,vc⟩ := exists_vertex_mem_three_shared_edges_of_dual_triangle data regular cyclic
    sphere two connected rotation ab bc ca
  change v∈(sharedInteriorEdgeOfAdjOfPairwiseUnique boundary allFaces uniq ab).val at va
  change v∈(sharedInteriorEdgeOfAdjOfPairwiseUnique boundary allFaces uniq bc).val at vb
  change v∈(sharedInteriorEdgeOfAdjOfPairwiseUnique boundary allFaces uniq ca).val at vc
  rw [shared first second a fg af ag ab] at va
  rw [shared second third b gh bg bh bc] at vb
  rw [shared third first c hf ch cf ca] at vc
  exact ⟨v,va,vb,vc⟩

end
end Mettapedia.GraphTheory.FourColor.CyclicFiveDualTriangle
