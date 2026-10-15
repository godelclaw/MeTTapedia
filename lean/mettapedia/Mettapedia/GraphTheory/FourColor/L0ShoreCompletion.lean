import Mettapedia.GraphTheory.FourColor.VertexShoreKempeTransport
import Mettapedia.GraphTheory.FourColor.OpenTangleVertexOccurrence
import Mettapedia.GraphTheory.FourColor.FullereneL0Geometry
import Mettapedia.GraphTheory.FourColor.L0BoundaryNormalization
import Mettapedia.GraphTheory.FourColor.L0NativeShoreGeometry
import Mettapedia.GraphTheory.FourColor.OpenTangleVertexSideReturn

/-! # Complete the same physical L₀ shore witness

An exact occurrence of the four-vertex path identifies the six original
port edges. Whenever their actual colours extend through that path, sewing
the supplied witness back reconstructs a proper full-source colouring.
Restriction gives the original shore field on every dart. This is
witness reconstruction, not an assumption of Kempe-class connectivity.
-/

namespace Mettapedia.GraphTheory.FourColor.L0ShoreCompletion

open SimpleGraph SimpleGraphDartRotation
open GoertzelV24OpenTangleComposition GoertzelV24OpenTangleComposition.OpenTangleData
open GoertzelV24PortTangleGluing GoertzelV24PortTangleGluing.PortTangle
open GoertzelV24RotationCutDartDecomposition GoertzelV24VertexSidePrimalKempeTrail
open GoertzelV24DeletedRegionRotationSplice GoertzelV24ComplementaryShoreBoundaryOrder
open FullereneL0Geometry FullereneL0ColourContract
open GoertzelV24PortTanglePhysicalKempeClosure
open GoertzelV24PortTangleCutParity
open GoertzelV24PhysicalKempeNoncrossingClosure
open L0RimCoclosure
open GoertzelV24FaceOrbitIncidence GoertzelV24FaceDualConnectedness
open GoertzelV24OrbitFaceTwoSided GoertzelV24OrbitFaceCurvatureBulk
open GoertzelV24TaitMatchingDecomposition PortTangleKempeHistory
open GoertzelV24HexagonPairingTargetAwareBoundary GoertzelV24TwoEdgeCutMinimality
open GoertzelV24RetainedRegionBoundaryOrder OpenTanglePortReplacement

noncomputable section
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false

variable {V : Type*} [Fintype V] [DecidableEq V]
  {G : SimpleGraph V} [DecidableRel G.Adj]
  (data : Data G) (deleted : Finset V)
  (inside : RetainedDart data.toRotationSystem (deletedSideKeep deleted))
  (occurrence : OpenTangleIsomorphism.Iso tree
    (ofVertexSide data.toRotationSystem (deletedSideKeep deleted) inside))

abbrev order := OpenTangleVertexOccurrence.ports data.toRotationSystem deleted inside tree occurrence

abbrev outer := (order data deleted inside occurrence 0).val

abbrev shore := vertexSidePortTangle data (deletedRegionKeep deleted) (outer data deleted inside occurrence)

abbrev exterior := OpenTangleVertexOccurrence.outside data.toRotationSystem deleted inside tree occurrence 0

/-- Native endpoint geometry supplies the reversed boundary order. The
deleted side is connected because its literal occurrence is the path tree.
Neither guard depends on a colouring or a successful repair. -/
theorem native_guards
    (three : L0ShoreBoundary.ThreeConnectedSource (exterior data deleted inside occurrence)
      (order data deleted inside occurrence).symm)
    (small : BridgelessSphericalCubicMapData
      ((exterior data deleted inside occurrence).composeRotationSystem tree
        (order data deleted inside occurrence).symm))
    (oldFaces : ∀ d, 5 ≤ (((exterior data deleted inside occurrence).composeRotationSystem tree
      (order data deleted inside occurrence).symm).faceOrbit d).card)
    (newFaces : ∀ d, (((exterior data deleted inside occurrence).composeRotationSystem pentagons
      (order data deleted inside occurrence).symm).faceOrbit d).card ≤ 6) :
    (G.induce {v | ¬deletedRegionKeep deleted v}).Connected ∧
      ∃ boundary : SixPortCyclicBondBoundaryData data.toRotationSystem (deletedRegionKeep deleted),
        boundary.order = L0BoundaryNormalization.reflection.trans (order data deleted inside occurrence) := by
  have insideConnected := OpenTangleVertexSideReturn.induce_connected data.toRotationSystem
    (deletedSideKeep deleted) inside (occurrence.connected tree_connected)
  have complementConnected : (G.induce {v | ¬deletedRegionKeep deleted v}).Connected := by
    simpa [GoertzelV24SimpleGraphFaceDualConnectedness.rotationPrimalGraph_toRotationSystem_eq,
      deletedSideKeep,deletedRegionKeep] using insideConnected
  have code := (L0NativeShoreGeometry.connected_and_cyclic
    (exterior data deleted inside occurrence) (order data deleted inside occurrence).symm
    three small oldFaces newFaces).2
  have cycle_eq : L0ShoreBoundary.cycle = finRotate 6 := by
    apply Equiv.ext
    intro p
    fin_cases p <;> decide +kernel
  rw [cycle_eq] at code
  have returned : returnCode (exterior data deleted inside occurrence) =
      retainedRegionBoundarySuccessor data.toRotationSystem (deletedRegionKeep deleted) :=
    OpenTangleVertexSideReturn.returnCode_eq data.toRotationSystem
      (deletedRegionKeep deleted) (outer data deleted inside occurrence)
  have backwards : (order data deleted inside occurrence).permCongr (finRotate 6)⁻¹ =
      retainedRegionBoundarySuccessor data.toRotationSystem (deletedRegionKeep deleted) := by
    apply Equiv.ext
    intro b
    have point := congrArg (fun f : Equiv.Perm (Fin 6) =>
      order data deleted inside occurrence (f ((order data deleted inside occurrence).symm b))) code
    simpa only [L0ShoreBoundary.shoreReturn,Equiv.permCongr_apply,
      Equiv.symm_symm,Equiv.apply_symm_apply,Equiv.symm_apply_apply,returned] using point.symm
  have forward : (L0BoundaryNormalization.reflection.trans (order data deleted inside occurrence)).permCongr
      (finRotate 6) = retainedRegionBoundarySuccessor data.toRotationSystem (deletedRegionKeep deleted) := by
    rw [← backwards]
    apply Equiv.ext
    intro b
    change order data deleted inside occurrence
      (L0BoundaryNormalization.reflection (finRotate 6
        (L0BoundaryNormalization.reflection ((order data deleted inside occurrence).symm b)))) = _
    rw [L0BoundaryNormalization.reflection_rotate]
    rfl
  exact ⟨complementConnected,⟨L0BoundaryNormalization.reflection.trans
    (order data deleted inside occurrence),forward⟩,rfl⟩

/-- All exposed half-edges and all retained internal edges read back the
supplied field. Only the literal three path-edge colours are filled in. -/
theorem complete (c : Coloring (shore data deleted inside occurrence)) (proper : IsProper c)
    (x : Fin 3 → Color)
    (extension : OldExtension (orderedWord (order data deleted inside occurrence) c) x) :
    ∃ full : G.EdgeColoring (Fin 3),
      VertexShoreKempeTransport.view data (deletedRegionKeep deleted) (outer data deleted inside occurrence)
        (FacialHexagonExteriorExchange.restrict full {v | deletedRegionKeep deleted v}) = c := by
  let outside := OpenTangleVertexOccurrence.outside data.toRotationSystem deleted inside tree occurrence 0
  let w := orderedWord (order data deleted inside occurrence) c
  let r := oldField w x
  have hl : OpenTangleClosedWitness.IsColor outside c.color :=
    ⟨c.invariant,by intro d e h ne; exact proper.2 d e h ne,proper.1⟩
  have hr0 := (old_proper_iff w x).mpr extension
  have hr : OpenTangleClosedWitness.IsColor tree r.color := by
    refine ⟨r.invariant,?_,hr0.1⟩
    intro d e h ne
    change (ofOpenTangleData tree).vert d = (ofOpenTangleData tree).vert e at h
    rw [tree_reduct] at h
    exact hr0.2 d e h ne
  have matched : ∀ b, c.color (.inr b) =
      r.color (.inr ((order data deleted inside occurrence).symm b)) := by
    intro b
    simp [r,oldField,w,orderedWord,word]
  obtain ⟨assembled,ha,read⟩ := OpenTangleClosedWitness.glueOpen outside tree
    (order data deleted inside occurrence).symm c.color r.color hl hr matched
  obtain ⟨result,hresult,readSource⟩ := OpenTangleVertexOccurrence.reassemble_colouring
    data.toRotationSystem deleted inside tree occurrence 0 assembled ha
  obtain ⟨full,indexed⟩ := VertexShoreKempeTransport.source_colour_index data result hresult
  refine ⟨full,Coloring.ext' ?_⟩
  funext d
  change GoertzelV24TaitMatchingDecomposition.taitColor
    (full (VertexShoreKempeTransport.originalEdge data (deletedRegionKeep deleted) d)) = c.color d
  rw [indexed]
  have actual := (readSource (composeDartEquiv (.inl d))).trans (read d)
  cases d <;> exact actual

/-- The remaining ordered equality pattern supplies its own literal path
witness; it does not need an additional successful-choice hypothesis. -/
theorem complete_locked (c : Coloring (shore data deleted inside occurrence)) (proper : IsProper c)
    (locked : L0BoundaryNormalization.Locked (orderedWord (order data deleted inside occurrence) c)) :
    ∃ full : G.EdgeColoring (Fin 3),
      VertexShoreKempeTransport.view data (deletedRegionKeep deleted) (outer data deleted inside occurrence)
        (FacialHexagonExteriorExchange.restrict full {v | deletedRegionKeep deleted v}) = c :=
  complete data deleted inside occurrence c proper _ (L0BoundaryNormalization.locked_old_extension _ locked)

/-- In the locked word `a,b,c,b,a,c`, observe the `c/b` component at port
three and test alternating `c/a` facial hexagons. All roles are tied to the
same actual boundary colours and complete source witness. -/
def ReducedLocked (c : Coloring (shore data deleted inside occurrence)) : Prop :=
  L0BoundaryNormalization.Locked (orderedWord (order data deleted inside occurrence) c) ∧
    ∃ (full : G.EdgeColoring (Fin 3)) (red blue purple : Fin 3),
      VertexShoreKempeTransport.view data (deletedRegionKeep deleted) (outer data deleted inside occurrence)
        (FacialHexagonExteriorExchange.restrict full {v | deletedRegionKeep deleted v}) = c ∧
      taitColor red = orderedWord (order data deleted inside occurrence) c 2 ∧
      taitColor blue = orderedWord (order data deleted inside occurrence) c 1 ∧
      taitColor purple = orderedWord (order data deleted inside occurrence) c 0 ∧
      ∀ face : Fin 6 → data.toRotationSystem.D,
        (∀ i, data.toRotationSystem.phi (face i) = face (i+1)) →
        Function.Injective (FacialHexagonColourExchange.port data face) →
        ∀ kept : (∀ p, deletedRegionKeep deleted (FacialHexagonColourExchange.port data face p)),
        (∀ i, full (FacialHexagonColourExchange.hexEdge data face i) =
          if i.val % 2 = 0 then red else purple) →
        ¬ ∀ p, (vertexSidePrimalKempeGraph data (deletedRegionKeep deleted)
          (outer data deleted inside occurrence) c (VertexShoreKempeTransport.pairOf red blue)).Reachable
          ((shore data deleted inside occurrence).vert (.inr (order data deleted inside occurrence 3)))
          ⟨FacialHexagonColourExchange.port data face p,kept p⟩

variable
  (twoSided : OrbitFacesTwoSided data.toRotationSystem)
  (dual : (interiorDualGraph (orbitFaceBoundary data.toRotationSystem)
    (Finset.univ : Finset (OrbitFace data.toRotationSystem))).Connected)
  (connected : G.Connected) (sphere : OrbitSphericalCubicMapData data.toRotationSystem)
  (cubic : data.toRotationSystem.IsCubic) (rotation : VertexRotationCyclic data.toRotationSystem)

include twoSided dual connected sphere cubic rotation

/-- Geometric minimization is available after normalization to the locked
word: literal path completion supplies the full witness, and actual
exterior histories supply every intermediate shore field. -/
theorem locked_reduced (c : Coloring (shore data deleted inside occurrence)) (proper : IsProper c)
    (locked : L0BoundaryNormalization.Locked (orderedWord (order data deleted inside occurrence) c)) :
    ∃ current : Coloring (shore data deleted inside occurrence),
      History (shore data deleted inside occurrence) c current ∧ IsProper current ∧
      word current = word c ∧ ReducedLocked data deleted inside occurrence current := by
  obtain ⟨full,completed⟩ := complete_locked data deleted inside occurrence c proper locked
  let atPort (p : Fin 6) := full (VertexShoreKempeTransport.originalEdge data
    (deletedRegionKeep deleted) (.inr (order data deleted inside occurrence p)))
  have colours (p : Fin 6) : taitColor (atPort p) = orderedWord (order data deleted inside occurrence) c p :=
    congrFun (congrArg Coloring.color completed) (.inr (order data deleted inside occurrence p))
  have triple := locked.2.2.2
  have red_blue : atPort 2 ≠ atPort 1 := by
    intro h
    exact triple.2.2.2.2.2 ((colours 1).symm.trans ((congrArg taitColor h).symm.trans (colours 2)))
  have red_purple : atPort 2 ≠ atPort 0 := by
    intro h
    exact triple.2.2.2.2.1 ((colours 0).symm.trans ((congrArg taitColor h).symm.trans (colours 2)))
  have blue_purple : atPort 1 ≠ atPort 0 := by
    intro h
    exact triple.2.2.2.1 ((colours 0).symm.trans ((congrArg taitColor h).symm.trans (colours 1)))
  obtain ⟨next,history,fixed,reduced⟩ := VertexShoreKempeTransport.exists_reduced_shore_field
    data (deletedRegionKeep deleted) (outer data deleted inside occurrence)
    twoSided dual connected sphere cubic rotation full (atPort 2) (atPort 1) (atPort 0)
    red_blue red_purple blue_purple (order data deleted inside occurrence 3).val.val.fst
  let current := VertexShoreKempeTransport.view data (deletedRegionKeep deleted)
    (outer data deleted inside occurrence)
    (FacialHexagonExteriorExchange.restrict next {v | deletedRegionKeep deleted v})
  have history' : History (shore data deleted inside occurrence) c current := by
    rw [completed] at history
    exact history
  have same : word current = word c := fixed.trans (congrArg word completed)
  have orderedSame : orderedWord (order data deleted inside occurrence) current =
      orderedWord (order data deleted inside occurrence) c := funext fun p => congrFun same _
  refine ⟨current,history',VertexShoreKempeTransport.view_proper _ _ _ _,same,?_,
    next,atPort 2,atPort 1,atPort 0,rfl,?_,?_,?_,?_⟩
  · rwa [orderedSame]
  · rw [orderedSame]; exact colours 2
  · rw [orderedSame]; exact colours 1
  · rw [orderedSame]; exact colours 0
  · intro face facial injective kept pattern absorbed
    apply reduced face facial injective kept pattern
    let inclusion : (CubicTwoColourGraph.graph next (atPort 2) (atPort 1)).induce
        {v | deletedRegionKeep deleted v} →g
        FacialHexagonExteriorExchange.keepVertices
          (CubicTwoColourGraph.graph next (atPort 2) (atPort 1)) {v | deletedRegionKeep deleted v} :=
      { toFun := Subtype.val, map_rel' := fun {x y} h => ⟨h,x.property,y.property⟩ }
    intro p
    have reach := absorbed p
    change (vertexSidePrimalKempeGraph data (deletedRegionKeep deleted)
      (outer data deleted inside occurrence)
      (VertexShoreKempeTransport.view data (deletedRegionKeep deleted) (outer data deleted inside occurrence)
        (FacialHexagonExteriorExchange.restrict next {v | deletedRegionKeep deleted v}))
      (VertexShoreKempeTransport.pairOf (atPort 2) (atPort 1))).Reachable _ _ at reach
    rw [VertexShoreKempeTransport.primal_graph_eq _ _ _ _ _ _ red_blue] at reach
    exact reach.map inclusion

/-- The two previously separate normal forms use one actual colouring
history. An exact path occurrence reaches a literal larger-rim witness or
the locked geometric normal form. No rim repair is asserted for the latter. -/
theorem rim_or_reduced_locked
    (complementConnected : (G.induce {v | ¬deletedRegionKeep deleted v}).Connected)
    (boundary : SixPortCyclicBondBoundaryData data.toRotationSystem (deletedRegionKeep deleted))
    (ordered : boundary.order = L0BoundaryNormalization.reflection.trans (order data deleted inside occurrence))
    (initial : Coloring (shore data deleted inside occurrence)) (proper : IsProper initial) :
    ∃ current : Coloring (shore data deleted inside occurrence),
      History (shore data deleted inside occurrence) initial current ∧ IsProper current ∧
      (Nonempty (Col expanded (orderedWord (order data deleted inside occurrence) current)) ∨
        ReducedLocked data deleted inside occurrence current) := by
  have noncrossing : ∀ (c : Coloring (shore data deleted inside occurrence)) (hc : IsProper c) pair,
      IsNoncrossingMatching (orderedPhysicalMate (order data deleted inside occurrence)
        (shore data deleted inside occurrence)
        (isCubic_vertexSidePortTangle _ _ _ cubic) c hc pair) := by
    intro c hc pair
    apply L0BoundaryNormalization.noncrossing_of_reflected_order
      (shore data deleted inside occurrence) (order data deleted inside occurrence) _ c hc pair
    rw [← ordered]
    exact orderedPhysicalMate_isNoncrossing data twoSided dual connected sphere cubic rotation
      (deletedRegionKeep deleted) complementConnected boundary (outer data deleted inside occurrence) c hc pair
  obtain ⟨current,history,currentProper,normal⟩ := L0BoundaryNormalization.physical_rim_or_locked
    (shore data deleted inside occurrence) (order data deleted inside occurrence)
    (isCubic_vertexSidePortTangle _ _ _ cubic) initial proper noncrossing
  rcases normal with rim | locked
  · exact ⟨current,history,currentProper,Or.inl rim⟩
  · obtain ⟨last,finishing,lastProper,_fixed,reduced⟩ :=
      locked_reduced data deleted inside occurrence twoSided dual connected sphere cubic rotation
        current currentProper locked
    exact ⟨last,History.trans _ history finishing,lastProper,Or.inr reduced⟩

/-- The independently admitted native endpoints supply both shore guards
in their correct orientation. Finishing and geometric normalization retain
the original six port names and one complete physical colouring history. -/
theorem native_rim_or_reduced_locked
    (three : L0ShoreBoundary.ThreeConnectedSource (exterior data deleted inside occurrence)
      (order data deleted inside occurrence).symm)
    (small : BridgelessSphericalCubicMapData
      ((exterior data deleted inside occurrence).composeRotationSystem tree
        (order data deleted inside occurrence).symm))
    (oldFaces : ∀ d, 5 ≤ (((exterior data deleted inside occurrence).composeRotationSystem tree
      (order data deleted inside occurrence).symm).faceOrbit d).card)
    (newFaces : ∀ d, (((exterior data deleted inside occurrence).composeRotationSystem pentagons
      (order data deleted inside occurrence).symm).faceOrbit d).card ≤ 6)
    (initial : Coloring (shore data deleted inside occurrence)) (proper : IsProper initial) :
    ∃ current : Coloring (shore data deleted inside occurrence),
      History (shore data deleted inside occurrence) initial current ∧ IsProper current ∧
      (Nonempty (Col expanded (orderedWord (order data deleted inside occurrence) current)) ∨
        ReducedLocked data deleted inside occurrence current) := by
  obtain ⟨complementConnected,boundary,ordered⟩ :=
    native_guards data deleted inside occurrence three small oldFaces newFaces
  exact rim_or_reduced_locked data deleted inside occurrence twoSided dual connected sphere cubic rotation
    complementConnected boundary ordered initial proper

end
end Mettapedia.GraphTheory.FourColor.L0ShoreCompletion
