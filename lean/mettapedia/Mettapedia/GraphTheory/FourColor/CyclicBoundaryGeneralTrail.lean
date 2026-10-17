import Mettapedia.GraphTheory.FourColor.GoertzelV24CyclicBoundaryAlternatingTrail

/-! # Separating trails with arbitrary boundary endpoint incidences

The boundary-arc obstruction also allows a route to use its endpoint
boundary edges. Equal endpoint darts need only reflexivity; distinct
ones use the existing cubic face-label law.
-/

namespace Mettapedia.GraphTheory.FourColor

namespace CyclicBoundaryGeneralTrail

open GoertzelV24CyclicBoundaryAlternatingTrail
open GoertzelV24ComplementaryRegionBoundaryOrder
open GoertzelV24CyclicBondBoundary
open GoertzelV24FaceDualConnectedness
open GoertzelV24FaceOrbitIncidence
open GoertzelV24FourEdgeCutAlternatingTrail
open GoertzelV24OrbitFaceCurvatureBulk
open GoertzelV24OrbitFaceTwoSided
open GoertzelV24RotationCutDartDecomposition
open GoertzelV24RetainedRegionBoundaryOrder
open GoertzelV24WalkFaceCut
open SimpleGraph
open SimpleGraphDartRotation

variable {V : Type*} [Fintype V] [DecidableEq V]
  {G : SimpleGraph V} [DecidableRel G.Adj]

noncomputable section
set_option backward.isDefEq.respectTransparency false

local instance graphEdgeSetDecidableEq : DecidableEq G.edgeSet :=
  Subtype.instDecidableEq

theorem no_disjoint_trail_between_boundary_arcs_any_endpoints
    (graphData : Data G)
    (htwoSided : OrbitFacesTwoSided graphData.toRotationSystem)
    (hdual : (interiorDualGraph
      (orbitFaceBoundary graphData.toRotationSystem)
      (Finset.univ : Finset (OrbitFace graphData.toRotationSystem))).Connected)
    (hconnected : G.Connected)
    (hsphere : OrbitSphericalCubicMapData graphData.toRotationSystem)
    (hcubic : graphData.toRotationSystem.IsCubic)
    (hrotation : VertexRotationCyclic graphData.toRotationSystem)
    (keep : V → Prop)
    (data : CyclicBondBoundaryData graphData.toRotationSystem keep)
    (cutPort leftPort rightPort : Fin data.length)
    (leftSteps rightSteps : Nat)
    (hleftPort :
      (finRotate data.length)^[leftSteps]
          (finRotate data.length cutPort) = leftPort)
    (hrightPort :
      (finRotate data.length)^[rightSteps] rightPort = cutPort)
    {base : V} (separator : G.Walk base base)
    (hseparator : separator.IsTrail)
    (hcut : (graphData.toRotationSystem.edgeOf
      (data.order cutPort).1.1).1 ∈ separator.edges)
    (hleftBoundary : (graphData.toRotationSystem.edgeOf
      (data.order leftPort).1.1).1 ∉ separator.edges)
    (hrightBoundary : (graphData.toRotationSystem.edgeOf
      (data.order rightPort).1.1).1 ∉ separator.edges)
    (hleftArc : ∀ index, index < leftSteps →
      (graphData.toRotationSystem.edgeOf
        (data.order ((finRotate data.length)^[index]
          (finRotate data.length cutPort))).1.1).1 ∉ separator.edges)
    (hrightArc : ∀ index, index < rightSteps →
      (graphData.toRotationSystem.edgeOf
        (data.order ((finRotate data.length)^[index] rightPort)).1.1).1 ∉
          separator.edges)
    (route : G.Walk
      (graphData.toRotationSystem.vertOf (data.order leftPort).1.1)
      (graphData.toRotationSystem.vertOf (data.order rightPort).1.1))
    (hrouteNil : ¬route.Nil) (hrouteTrail : route.IsTrail)
    (hrouteDisjoint : ∀ edge : G.edgeSet,
      edge.1 ∈ route.edges → edge.1 ∉ separator.edges) :
    False := by
  rcases exists_orbitFaceLabeling_ne_alpha_iff_mem_edges_of_isTrail
      graphData htwoSided hdual hconnected hsphere separator hseparator with
    ⟨labels, _hlabels, hexact⟩
  let dCut := (data.order cutPort).1.1
  let dNext := (data.order (finRotate data.length cutPort)).1.1
  let dLeft := (data.order leftPort).1.1
  let dRight := (data.order rightPort).1.1
  have hcutNe :
      labels (dartOrbitFace graphData.toRotationSystem dCut) ≠
        labels (dartOrbitFace graphData.toRotationSystem
          (graphData.toRotationSystem.alpha dCut)) :=
    (hexact dCut).2 hcut
  have hcutNext :
      dartOrbitFace graphData.toRotationSystem
          (graphData.toRotationSystem.alpha dCut) =
        dartOrbitFace graphData.toRotationSystem dNext := by
    simpa [dCut, dNext] using boundaryOrder_alpha_sameFace_next
      graphData keep data cutPort
  have hnextLeft :
      labels (dartOrbitFace graphData.toRotationSystem dNext) =
        labels (dartOrbitFace graphData.toRotationSystem dLeft) := by
    have hpropagate := labels_eq_iterate_of_boundaryEdges_not_cut
      graphData keep data labels
      (fun edge : G.edgeSet => edge.1 ∈ separator.edges) hexact
      (finRotate data.length cutPort) leftSteps hleftArc
    rw [hleftPort] at hpropagate
    exact hpropagate
  have hrightCut :
      labels (dartOrbitFace graphData.toRotationSystem dRight) =
        labels (dartOrbitFace graphData.toRotationSystem dCut) := by
    have hpropagate := labels_eq_iterate_of_boundaryEdges_not_cut
      graphData keep data labels
      (fun edge : G.edgeSet => edge.1 ∈ separator.edges) hexact
      rightPort rightSteps hrightArc
    rw [hrightPort] at hpropagate
    exact hpropagate
  have hleftRightNe :
      labels (dartOrbitFace graphData.toRotationSystem dLeft) ≠
        labels (dartOrbitFace graphData.toRotationSystem dRight) := by
    intro heq
    apply hcutNe
    calc
      labels (dartOrbitFace graphData.toRotationSystem dCut) =
          labels (dartOrbitFace graphData.toRotationSystem dRight) :=
        hrightCut.symm
      _ = labels (dartOrbitFace graphData.toRotationSystem dLeft) := heq.symm
      _ = labels (dartOrbitFace graphData.toRotationSystem dNext) :=
        hnextLeft.symm
      _ = labels (dartOrbitFace graphData.toRotationSystem
            (graphData.toRotationSystem.alpha dCut)) :=
        congrArg labels hcutNext.symm
  have hrouteExact : ∀ dart : graphData.toRotationSystem.D,
      labels (dartOrbitFace graphData.toRotationSystem dart) ≠
          labels (dartOrbitFace graphData.toRotationSystem
            (graphData.toRotationSystem.alpha dart)) ↔
        (graphData.toRotationSystem.edgeOf dart).1 ∈ separator.edges :=
    hexact
  have hfirstNot :
      (graphData.toRotationSystem.edgeOf (route.firstDart hrouteNil)).1 ∉
        separator.edges := by
    apply hrouteDisjoint
    change (route.firstDart hrouteNil).edge ∈ route.edges
    rw [route.edge_firstDart hrouteNil]
    exact route.mk_start_snd_mem_edges hrouteNil
  have hlastNot :
      (graphData.toRotationSystem.edgeOf
        (graphData.toRotationSystem.alpha
          (route.lastDart hrouteNil))).1 ∉ separator.edges := by
    rw [graphData.toRotationSystem.edge_alpha]
    apply hrouteDisjoint
    change (route.lastDart hrouteNil).edge ∈ route.edges
    rw [route.edge_lastDart hrouteNil]
    exact route.mk_penultimate_end_mem_edges hrouteNil
  have hfirstLabels :
      labels (dartOrbitFace graphData.toRotationSystem dLeft) =
        labels (dartOrbitFace graphData.toRotationSystem
          (route.firstDart hrouteNil)) := by
    by_cases same : route.firstDart hrouteNil = dLeft
    · rw [same]
    · apply graphData.toRotationSystem.labels_eq_of_distinct_dartsAt_of_edges_not_cut
        hcubic hrotation labels
          (fun edge : G.edgeSet => edge.1 ∈ separator.edges)
          hrouteExact dLeft (route.firstDart hrouteNil)
      · simp [dLeft]
      · exact fun h => same h.symm
      · exact hleftBoundary
      · exact hfirstNot
  have hlastLabels :
      labels (dartOrbitFace graphData.toRotationSystem
          (graphData.toRotationSystem.alpha (route.lastDart hrouteNil))) =
        labels (dartOrbitFace graphData.toRotationSystem dRight) := by
    by_cases same : graphData.toRotationSystem.alpha (route.lastDart hrouteNil) = dRight
    · rw [same]
    · apply graphData.toRotationSystem.labels_eq_of_distinct_dartsAt_of_edges_not_cut
        hcubic hrotation labels
          (fun edge : G.edgeSet => edge.1 ∈ separator.edges)
          hrouteExact
          (graphData.toRotationSystem.alpha (route.lastDart hrouteNil)) dRight
      · simp [dRight]
      · exact same
      · exact hlastNot
      · exact hrightBoundary
  have htransport :=
    graphData.trail_labels_eq_firstDart_alpha_lastDart_of_walk_edges_not_cut
      hcubic hrotation labels
        (fun edge : G.edgeSet => edge.1 ∈ separator.edges)
        hrouteExact route hrouteNil hrouteTrail hrouteDisjoint
  apply hleftRightNe
  exact hfirstLabels.trans (htransport.trans hlastLabels)


end
end CyclicBoundaryGeneralTrail
end Mettapedia.GraphTheory.FourColor
