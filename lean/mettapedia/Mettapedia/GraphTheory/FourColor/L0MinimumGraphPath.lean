import Mettapedia.GraphTheory.FourColor.L0PairTracePathAlignment
import Mettapedia.GraphTheory.FourColor.GoertzelV24RotationSystemPrimalGeometryTransport
import Mettapedia.GraphTheory.FourColor.GoertzelV24RotationSystemPrimalColorTransport

/-! # Actual minimum positions in the graph-backed repair traces

The canonical primal dart equivalence preserves every original path dart.
All three repair traces therefore use the literal original path and all six
ordered ports of the same native occurrence. This establishes path
correspondence, not the remaining repair or larger-region supply theorem.
-/
namespace Mettapedia.GraphTheory.FourColor.L0MinimumGraphPath

open _root_.SimpleGraph SimpleGraphDartRotation
open GoertzelV24OpenTangleComposition FullereneL0ColourContract
open GoertzelV24RotationSystemPrimalGraphBacking
open GoertzelV24FaceDualConnectedness
open L0MinimumPathAlignment L0MinimumPairPositions
open L0SewnCircuitCount (source outside)
open GoertzelV24PortTangleGluing GoertzelV24PortTangleGluing.PortTangle
open GoertzelV24PortTangleCutParity GoertzelV24HexagonPairingTargetAwareBoundary
open GoertzelV24PhysicalKempeNoncrossingClosure GoertzelV24PortTanglePhysicalKempeClosure
open GoertzelV24TwoEdgeCutMinimality GoertzelV24OrbitFaceTwoSided
open GoertzelV24FaceOrbitIncidence PortTangleKempeHistory
open FullereneL0Geometry L0ShoreBoundary L0MinimumEndFaces L0MinimumMarkedRegion
open GoertzelV24RotationSystemPrimalGeometryTransport
open GoertzelV24RotationSystemPrimalColorTransport

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

variable {V : Type} [Fintype V] [DecidableEq V]
  {G : SimpleGraph V} [DecidableRel G.Adj]

/-- The repair trace is determined by the source-relative shared edge.
The middle placement uses the opposite orientation of that shared edge. -/
def tracePath (data : Data G) (root : G.Dart) (k : Fin 3) : OldD → G.Dart :=
  ![fun d => L0WiredCapTrace.dart data root (L0WiredCapPath.pathSlot d),
    fun d => L0FarPairTrace.dart data root.symm (L0FarPairPath.pathSlot d),
    fun d => L0RedClosingTrace.dart data root (L0RedClosingPath.pathSlot d)] k

theorem tracePath_corner (data : Data G) (root : G.Dart)
    (cubic : PhysicalForkCodeFaces.Cubic3 data.toRotationSystem)
    (k : Fin 3) (d : OldD) :
    tracePath data root k d=pathAtBlue data.toRotationSystem
      (cornerPort data.toRotationSystem root (3-k.val)) d := by
  fin_cases k
  · exact L0PairTracePathAlignment.last_corner_path data root cubic d
  · exact L0PairTracePathAlignment.middle_corner_path data root cubic d
  · exact L0PairTracePathAlignment.first_corner_path data root cubic d

variable {E : Type} [Fintype E] [DecidableEq E]
  (RS : RotationSystem V E) (injective : Function.Injective RS.endpoints)

local instance primalAdj : DecidableRel (rotationPrimalGraph RS).Adj := Classical.decRel _

/-- Cyclic cubic source stars transfer through the same exact dart
equivalence used for the path and port identities. -/
theorem graph_cubic3 (cubic : PhysicalForkCodeFaces.Cubic3 RS) :
    PhysicalForkCodeFaces.Cubic3 (graphData RS injective).toRotationSystem := by
  let e := primalDartEquiv RS injective
  have hr (d) : e (RS.rho d)=(graphData RS injective).toRotationSystem.rho (e d) :=
    primalDartEquiv_rho RS injective d
  refine ⟨?_,?_,?_⟩
  · intro x
    obtain ⟨d,rfl⟩ := e.surjective x
    rw [← hr,← hr,← hr,cubic.cube]
  · intro x y same
    obtain ⟨d,rfl⟩ := e.surjective x
    obtain ⟨d',rfl⟩ := e.surjective y
    change RS.vertOf d'=RS.vertOf d at same
    rcases cubic.fiber d d' same with equal|equal|equal
    · exact .inl (congrArg e equal)
    · exact .inr (.inl ((congrArg e equal).trans (hr d)))
    · exact .inr (.inr ((congrArg e equal).trans ((hr (RS.rho d)).trans (congrArg _ (hr d)))))
  · intro x same
    obtain ⟨d,rfl⟩ := e.surjective x
    exact cubic.moves d (e.injective ((hr d).trans same))

/-- The full graph-backed field is transported from the same source
field. It does not select another colouring with the same boundary. -/
def graphField (C : RS.EdgeColoring Color) :
    (graphData RS injective).toRotationSystem.EdgeColoring Color where
  toFun := graphEdgeColoring RS injective C
  map_rel' := by
    intro e f adjacent
    apply (graphEdgeColoring RS injective C).map_rel'
    rwa [← GoertzelV24SimpleGraphTaitBridge.toRotationSystem_edgeAdjacencyGraph_eq_lineGraph
      (graphData RS injective)]

theorem graphField_read (C : RS.EdgeColoring Color) (d : RS.D) :
    graphField RS injective C ((graphData RS injective).toRotationSystem.edgeOf
      (primalDartEquiv RS injective d))=C (RS.edgeOf d) := by
  change graphEdgeColoring RS injective C _=_
  rw [graphData_edgeOf_primalDartEquiv_eq_edgeEquiv,graphEdgeColoring_apply]

theorem graphField_tait (C : RS.EdgeColoring Color) (tait : RS.IsTaitEdgeColoring C) :
    (graphData RS injective).toRotationSystem.IsTaitEdgeColoring
      (graphField RS injective C) := by
  intro e
  exact graphEdgeColoring_isTait RS injective C tait e

variable {I : Type} [Fintype I] [DecidableEq I]
  (O : OpenTangleData V I (Fin 6))

/-- Every original dart, including all ordered ports, is the same dart
in the selected graph-backed repair trace. No source path is substituted. -/
theorem original_path_in_repair_trace
    (simple : Function.Injective (source O).endpoints)
    (cubic : PhysicalForkCodeFaces.Cubic3 (source O))
    (five : ((source O).faceOrbit (endDart O)).card=5)
    (k : Fin 3) (d : OldD) :
    tracePath (graphData (source O) simple)
      (primalDartEquiv (source O) simple (pairRoot O k)) k d=
        primalDartEquiv (source O) simple (composeDartEquiv (.inr d)) := by
  let e := primalDartEquiv (source O) simple
  let data := graphData (source O) simple
  have ha (x) : e ((source O).alpha x)=data.toRotationSystem.alpha (e x) :=
    primalDartEquiv_alpha (source O) simple x
  have hr (x) : e ((source O).rho x)=data.toRotationSystem.rho (e x) :=
    primalDartEquiv_rho (source O) simple x
  calc
    _ = pathAtBlue data.toRotationSystem
        (cornerPort data.toRotationSystem (e (pairRoot O k)) (3-k.val)) d :=
      tracePath_corner data _ (graph_cubic3 (source O) simple cubic) k d
    _ = e (pathAtBlue (source O)
        (cornerPort (source O) (pairRoot O k) (3-k.val)) d) := by
      rw [← cornerPort_map (source O) data.toRotationSystem e ha hr]
      exact (pathAtBlue_map (source O) data.toRotationSystem e ha hr _ d).symm
    _ = e (composeDartEquiv (.inr d)) :=
      congrArg e (original_path_at_position O five k d)


/-- The selected trace reads the compatible original path witness of
this very reached field on all twelve darts. -/
theorem original_path_field
    (simple : Function.Injective (source O).endpoints)
    (cubic : PhysicalForkCodeFaces.Cubic3 (source O))
    (five : ((source O).faceOrbit (endDart O)).card=5)
    (initial : Coloring (outside O)) (w : Witness O initial (sector O 2))
    (k : Fin 3) (d : OldD) :
    graphField (source O) simple w.full
      ((graphData (source O) simple).toRotationSystem.edgeOf
        (tracePath (graphData (source O) simple)
          (primalDartEquiv (source O) simple (pairRoot O k)) k d))=
      (oldField (L0PhysicalCircuitCount.fieldWord w.after) L0SewnCircuitCount.pathColors).color d := by
  rw [original_path_in_repair_trace O simple cubic five,graphField_read]
  exact w.read (.inr d)

/-- Independent native minimum supply now retains the exact graph-backed
repair path and all its ordered ports. The larger-region alternative and
successful repair itself are not discharged by this correspondence. -/
theorem trapped_class_supplies_aligned_pair_or_larger_minimum
    (initial : Coloring (outside O))
    (sphere : BridgelessSphericalCubicMapData (source O))
    (noncrossing : ∀ (c : Coloring (outside O)) (hc : IsProper c) pair,
      IsNoncrossingMatching (orderedPhysicalMate (Equiv.refl _) (outside O)
        (L0AffectedClosedComponent.exteriorCubic O sphere) c hc pair))
    (trapped : ∀ last, History (outside O) initial last → ¬ L0RimCoclosure.Ready (word last))
    (simple : Function.Injective (source O).endpoints)
    (two : OrbitFacesTwoSided (source O)) (proper : IsProper initial)
    (three : ThreeConnectedSource O (Equiv.refl (Fin 6)))
    (oldFaces : ∀ d, ((source O).faceOrbit d).card=5 ∨ ((source O).faceOrbit d).card=6)
    (newFaces : ∀ d,
      ((O.composeRotationSystem pentagons (Equiv.refl (Fin 6))).faceOrbit d).card≤6) :
    ∃ w : Witness O initial (sector O 2),
      (∀ next : Witness O initial (sector O 2), w.faces.card≤next.faces.card) ∧
      (∀ p : Fin 6, sector O p∈w.faces ↔ p=5) ∧
      (∃ other∈w.faces, other≠sector O 5 ∧ (orbitFaceDarts (source O) other).card=5) ∧
      ((∃ k : Fin 3, PairAt O w.faces k ∧
        ∀ d : OldD,
          tracePath (graphData (source O) simple)
            (primalDartEquiv (source O) simple (pairRoot O k)) k d=
              primalDartEquiv (source O) simple (composeDartEquiv (.inr d))) ∨
        3≤w.faces.card) := by
  obtain ⟨w,minimal,membership,pentagon,other,alternatives⟩ :=
    trapped_class_supplies_position_or_larger_minimum O initial sphere noncrossing trapped
      simple two proper three oldFaces newFaces
  refine ⟨w,minimal,membership,other,?_⟩
  rcases alternatives with ⟨k,pair⟩|large
  · have five : ((source O).faceOrbit (endDart O)).card=5 := by
      simpa only [sector,endDart,orbitFaceDarts_dartOrbitFace_eq_faceOrbit] using pentagon
    exact .inl ⟨k,pair,original_path_in_repair_trace O simple
      (PhysicalForkCodeFaces.cubic3_of (source O) sphere.spherical.cubic sphere.vertexRotationCyclic)
      five k⟩
  · exact .inr large

end
end Mettapedia.GraphTheory.FourColor.L0MinimumGraphPath
