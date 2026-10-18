import Mettapedia.GraphTheory.FourColor.L0QuadrilateralEndField
import Mettapedia.GraphTheory.FourColor.OpenOccurrenceNoncrossing
import Mettapedia.GraphTheory.FourColor.PortTanglePhysicalReindex

/-! # Reconstructing the original map at a single quadrilateral end

The exact occurrence supplies its complementary cyclic order. The same
proper exterior field supplies the seven-port word, and physical planarity
supplies its noncrossing mate. The uniform interval repair then sews back
a complete colouring of the original larger map.
-/

namespace Mettapedia.GraphTheory.FourColor.L0QuadrilateralEndFinish

open Equiv
open GoertzelV24OpenTangleComposition GoertzelV24OpenTangleComposition.OpenTangleData
open GoertzelV24CompositeSeamMultigraph GoertzelV24BoundaryEssentialGluing
open GoertzelV24BoundaryEssentialGluing.Multigraph
open GoertzelV24RotationCutDartDecomposition GoertzelV24DeletedRegionRotationSplice
open GoertzelV24VertexSideReassembly GoertzelV24VertexSideOpenTangle
open GoertzelV24ComplementaryShoreBoundaryOrder
open GoertzelV24PortTangleGluing GoertzelV24PortTangleGluing.PortTangle
open GoertzelV24PortTangleCutParity GoertzelV24PortTanglePhysicalKempeClosure
open GoertzelV24HexagonPairingTargetAwareBoundary
open GoertzelV24TwoEdgeCutMinimality PhysicalForkCodeFaces FullereneL0Geometry
open OpenTanglePortReplacement OpenTangleMarkedFace SerialTangleFaceTransfer SerialTangleFaceCode
open PermutationFirstReturnRestriction GoertzelV24OrderedCutFaceReturnProfile
open Compositional.CyclicBoundaryMatching Compositional.BoundaryKempeSwitch
open L0MinimumMarkedRegion L0MinimumEndFaces
open L0SewnCircuitCount (source outside)
open PortTangleKempeRestriction
open L0QuadrilateralEndField
open scoped Matrix

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

abbrev patch := L0QuadrilateralEndGeometry.openPiece

private instance boundaryDecidable (d : L0QuadrilateralEndRepair.Interior ⊕ Fin 7) :
    Decidable (Boundary d) := by
  cases d with
  | inl _ => exact isFalse id
  | inr _ => exact isTrue trivial

theorem patch_return (p : Fin 7) : returnCode patch p=finRotate 7 p := by
  have finite : ∀ p : Fin 7, ∃ n : Fin 6, 0 < n.val ∧
      ((openPhi patch)^n.val) (.inr p)=.inr (finRotate 7 p) ∧
      ∀ i : Fin 6, 0 < i.val → i.val < n.val →
        ¬Boundary (((openPhi patch)^i.val) (.inr p)) := by decide +kernel
  obtain ⟨n,positive,last,first⟩ := finite p
  have arc : ReturnArc (openPhi patch) Boundary (.inr p) (.inr (finRotate 7 p)) n.val :=
    ⟨positive,last,fun i hi hn => first ⟨i,by omega⟩ hi hn⟩
  have ret := nextHit_eq_of_returnArc (openPhi patch) Boundary
    ⟨.inr p,trivial⟩ ⟨.inr (finRotate 7 p),trivial⟩ arc
  change boundaryCoordinate _ _ (nextHitPerm (openPhi patch) Boundary ⟨.inr p,trivial⟩)=_
  rw [ret]
  rfl

private def successorEdge : Fin 10 → Fin 13 := ![0,1,2,3,4,5,6,0,11,12]

private theorem successor_step (i : Fin 10) (ne : i≠7) :
    (sideMultigraph patch).Step i.castSucc i.succ := by
  have ends : ∀ i : Fin 10, i≠7 →
      patch.interiorVert (successorEdge i,false)=i.castSucc ∧
      patch.interiorVert (successorEdge i,true)=i.succ := by decide +kernel
  refine ⟨sideEdgeOf patch (successorEdge i,false),by simp,?_⟩
  have h := sideMultigraph_ends patch (successorEdge i,false)
  change ((sideMultigraph patch).fst _=patch.interiorVert (successorEdge i,false) ∧
      (sideMultigraph patch).snd _=patch.interiorVert (successorEdge i,true)) ∨
    ((sideMultigraph patch).fst _=patch.interiorVert (successorEdge i,true) ∧
      (sideMultigraph patch).snd _=patch.interiorVert (successorEdge i,false)) at h
  rwa [(ends i ne).1,(ends i ne).2] at h

private theorem eight_step : (sideMultigraph patch).Step 0 8 := by
  refine ⟨sideEdgeOf patch (9,false),by simp,?_⟩
  exact sideMultigraph_ends patch (9,false)

theorem patch_connected : (sideMultigraph patch).Connected := by
  have fromZero : ∀ v : Fin 11, (sideMultigraph patch).Reach 0 v := by
    intro v
    induction v using Fin.induction with
    | zero => exact .refl
    | succ i ih =>
      by_cases eq : i=7
      · subst i; exact .single eight_step
      · exact ih.trans (.single (successor_step i eq))
  intro u v
  exact (Multigraph.reach_symm (fromZero u)).trans (fromZero v)

variable {V I : Type} [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I]
  (O : OpenTangleData V I (Fin 6))
  (cubic : Cubic3 (RS O)) (simple : Function.Injective (RS O).endpoints)
  (period : ((RS O).phi^5) (L0QuadrilateralEndGeometry.coreDart O (.inr 0))=
    L0QuadrilateralEndGeometry.coreDart O (.inr 0))
  (injective : Function.Injective (L0QuadrilateralEndGeometry.vertex O))
  (exposed : ∀ p : PartialCubicDartSeparation.Realization.Unpaired
      (P := L0QuadrilateralEndGeometry.diagram),
    ¬ (L0QuadrilateralEndGeometry.realization O cubic simple period).imageSide
      ((L0QuadrilateralEndGeometry.realization O cubic simple period).dart p.val).snd)

abbrev T := exterior O cubic simple period injective exposed
abbrev Q := shore O (root O cubic simple period injective exposed)
abbrev order := ports O cubic simple period injective exposed

theorem outside_cubic (sphere : BridgelessSphericalCubicMapData (RS O)) :
    GoertzelV24PortTangleCutParity.IsCubic (ofOpenTangleData (Q O cubic simple period injective exposed)) :=
  isCubic_ofOpenTangleData _ (openIsCubic_ofVertexSide _ _ _ sphere.spherical.cubic)

theorem indexed_cubic (sphere : BridgelessSphericalCubicMapData (RS O)) :
    GoertzelV24PortTangleCutParity.IsCubic (T O cubic simple period injective exposed) :=
  L0JunctionPlacement.cubic_reindexed _ _ (outside_cubic O cubic simple period injective exposed sphere)

theorem noncrossing (sphere : BridgelessSphericalCubicMapData (RS O))
    (c : Coloring (T O cubic simple period injective exposed)) (proper : IsProper c)
    (pair : TaitColorPair) :
    IsNoncrossingMatching (physicalMate _ (indexed_cubic O cubic simple period injective exposed sphere)
      c proper pair) := by
  let ct := outside_cubic O cubic simple period injective exposed sphere
  let cp := L0JunctionPlacement.proper_unindex _ (order O cubic simple period injective exposed) c proper
  have result := OpenOccurrenceNoncrossing.physical_noncrossing (RS O) simple
    (L0QuadrilateralEndGeometry.keep O) (L0QuadrilateralEndGeometry.insideRoot O)
    patch (occurrence O cubic simple period injective exposed) sphere patch_connected (by decide)
    patch_return (keep O) (by
      funext v
      apply propext
      simp only [L0QuadrilateralEndGeometry.keep,keep,deletedSideKeep,not_not])
    (order O cubic simple period injective exposed)
    (fun p => complementBoundaryAlphaEquiv_symm_val (RS O)
      (L0QuadrilateralEndGeometry.deleted O) ((occurrence O cubic simple period injective exposed).boundary p))
    (root O cubic simple period injective exposed) ct
    (unindex _ (order O cubic simple period injective exposed) c) cp pair
  have equal : physicalMateInCoordinates (order O cubic simple period injective exposed) _ ct
      (unindex _ (order O cubic simple period injective exposed) c) cp pair=
      physicalMate _ (indexed_cubic O cubic simple period injective exposed sphere) c proper pair := by
    funext p
    change (order O cubic simple period injective exposed).symm
      (physicalMate _ ct (unindex _ (order O cubic simple period injective exposed) c) cp pair
        ((order O cubic simple period injective exposed) p))=_
    rw [mate_unindex (ofOpenTangleData (Q O cubic simple period injective exposed))
      (order O cubic simple period injective exposed) ct c proper pair p]
    simp only [Equiv.symm_apply_apply]
  rw [equal] at result
  exact result

include cubic simple period injective exposed in
/-- A single marked quadrilateral end reconstructs the actual larger map.
The proper exterior, its word and its noncrossing mate are all supplied. -/
theorem single_face_reconstructs
    (sphere : BridgelessSphericalCubicMapData (RS O))
    (initial : Coloring (outside O)) (baseFace : GoertzelV24FaceOrbitIncidence.OrbitFace (source O))
    (w : Witness O initial baseFace) (oldCubic : Cubic3 (source O))
    (two : GoertzelV24OrbitFaceTwoSided.OrbitFacesTwoSided (source O))
    (single : w.faces={sector O 5}) : RotationSystemTaitColorable (RS O) := by
  let c := indexed O cubic simple period injective exposed w.field
  let cp := indexed_proper O cubic simple period injective exposed w.field w.proper
  let ct := indexed_cubic O cubic simple period injective exposed sphere
  have shape := supplied_word O cubic simple period injective exposed initial baseFace w oldCubic two single
  obtain ⟨d,history,proper,⟨inside⟩⟩ := L0QuadrilateralEndRepair.physical_repair
    (T O cubic simple period injective exposed) ct c cp shape
    (noncrossing O cubic simple period injective exposed sphere c cp .redPurple)
  let out := unindex _ (order O cubic simple period injective exposed) d
  have outProper := L0JunctionPlacement.proper_unindex _ (order O cubic simple period injective exposed) d proper
  let inside' : Col (ofOpenTangleData patch) (word d) := by
    rw [L0QuadrilateralEndGeometry.open_reduct]
    exact inside
  have inProper := inside'.property.1
  have hl : OpenTangleClosedWitness.IsColor (Q O cubic simple period injective exposed) out.color :=
    ⟨out.invariant,fun h ne => outProper.2 _ _ h ne,outProper.1⟩
  have hr : OpenTangleClosedWitness.IsColor patch inside'.val.color :=
    ⟨inside'.val.invariant,fun h ne => inProper.2 _ _ h ne,inProper.1⟩
  obtain ⟨full,properFull,_⟩ := OpenTangleClosedWitness.glueOpen_full
    (Q O cubic simple period injective exposed) patch (order O cubic simple period injective exposed).symm
    out.color inside'.val.color hl hr (fun p => (congrFun inside'.property.2
      ((order O cubic simple period injective exposed).symm p)).symm)
  exact (OpenTangleVertexOccurrence.colorable_iff (RS O)
    (L0QuadrilateralEndGeometry.deleted O) (L0QuadrilateralEndGeometry.insideRoot O)
    patch (occurrence O cubic simple period injective exposed) 0).mp ⟨full,properFull⟩

end
end Mettapedia.GraphTheory.FourColor.L0QuadrilateralEndFinish
