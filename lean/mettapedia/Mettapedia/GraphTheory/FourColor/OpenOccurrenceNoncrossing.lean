import Mettapedia.GraphTheory.FourColor.OpenTanglePrimalShore
import Mettapedia.GraphTheory.FourColor.L0OriginalMinimumSupply

/-! # Actual noncrossing mates outside an exact open-piece occurrence

A connected patch with a certified cyclic return supplies its complementary
boundary order. Canonical graph backing preserves both shores and the same
colouring. Physical component mates in the complement are therefore
noncrossing in the patch coordinates, without connectedness of the complement.
-/

namespace Mettapedia.GraphTheory.FourColor.OpenOccurrenceNoncrossing

open Equiv
open GoertzelV24OpenTangleComposition GoertzelV24OpenTangleComposition.OpenTangleData
open GoertzelV24RotationCutDartDecomposition GoertzelV24FaceDualConnectedness
open GoertzelV24RotationSystemPrimalGraphBacking GoertzelV24TwoEdgeCutMinimality
open GoertzelV24PortTangleGluing GoertzelV24PortTangleGluing.PortTangle
open GoertzelV24PortTangleCutParity GoertzelV24PortTanglePhysicalKempeClosure
open GoertzelV24HexagonPairingTargetAwareBoundary
open GoertzelV24CyclicBondBoundary OpenTanglePortReplacement
open GoertzelV24RetainedRegionBoundaryOrder
open Compositional.CyclicBoundaryMatching Compositional.BoundaryKempeSwitch
open OpenTanglePrimalShore

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

variable {V E W J : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  [Fintype W] [DecidableEq W] [Fintype J] [DecidableEq J]
  {n : Nat} (RS : RotationSystem V E) (simple : Function.Injective RS.endpoints)
  (keep : V → Prop) (inside : RetainedDart RS keep)
  (P : OpenTangleData W J (Fin n))
  (occ : OpenTangleIsomorphism.Iso P (ofVertexSide RS keep inside))

local instance adj : DecidableRel (rotationPrimalGraph RS).Adj := Classical.decRel _

abbrev insideIso := compose occ (iso RS simple keep inside)

def boundaryData (two : 2≤n) (returns : ∀ p : Fin n, returnCode P p=finRotate n p) :
    CyclicBondBoundaryData (backed RS simple) keep where
  length := n
  two_le_length := two
  order := (insideIso RS simple keep inside P occ).boundary
  successor_eq := by
    have code := (insideIso RS simple keep inside P occ).returnCode
    rw [OpenTangleVertexSideReturn.returnCode_eq] at code
    apply Equiv.ext
    intro b
    obtain ⟨p,rfl⟩ := (insideIso RS simple keep inside P occ).boundary.surjective b
    have result := congrArg (fun f => f ((insideIso RS simple keep inside P occ).boundary p)) code
    simpa only [Equiv.permCongr_apply,Equiv.symm_apply_apply,returns,finRotate_apply] using result

include simple in
theorem physical_noncrossing
    (sphere : BridgelessSphericalCubicMapData RS)
    (connectedP : (GoertzelV24CompositeSeamMultigraph.sideMultigraph P).Connected)
    (two : 2≤n) (returns : ∀ p : Fin n, returnCode P p=finRotate n p)
    (outsideKeep : V → Prop) (complement : (fun v => ¬keep v)=outsideKeep)
    (order : Fin n ≃ BoundaryDart RS outsideKeep)
    (reading : ∀ p, (order p).val.val=RS.alpha (occ.boundary p).val.val)
    (outer : RetainedDart RS outsideKeep)
    (cubic : GoertzelV24PortTangleCutParity.IsCubic (ofOpenTangleData (ofVertexSide RS outsideKeep outer)))
    (c : Coloring (ofOpenTangleData (ofVertexSide RS outsideKeep outer)))
    (proper : IsProper c) (pair : TaitColorPair) :
    IsNoncrossingMatching (physicalMateInCoordinates order
      (ofOpenTangleData (ofVertexSide RS outsideKeep outer)) cubic c proper pair) := by
  let data := graphData RS simple
  let rs := data.toRotationSystem
  let e := portIso (iso RS simple outsideKeep outer)
  have geometry : BridgelessSphericalCubicMapData rs :=
    RotationSystemExactTransport.mapClass RS rs (primalDartEquiv RS simple) (Equiv.refl _)
      (primalDartEquiv_alpha RS simple) (fun _ => rfl) (primalDartEquiv_rho RS simple) sphere
  have facesTwo := GoertzelV24BridgelessFaceTwoSided.BridgelessSphericalCubicMapData.orbitFacesTwoSided
    rs geometry
  have connected := OpenTangleVertexSideReturn.induce_connected rs keep
    (retained RS simple keep inside) ((insideIso RS simple keep inside P occ).connected connectedP)
  have connectedOriginal : ((rotationPrimalGraph RS).induce {v | keep v}).Connected := by
    have same := GoertzelV24SimpleGraphFaceDualConnectedness.rotationPrimalGraph_toRotationSystem_eq
      (rotationPrimalGraph RS) data
    rwa [same] at connected
  let bd := boundaryData RS simple keep inside P occ two returns
  have across (p : Fin n) :
      ((order.trans e.boundary) p).val.val=rs.alpha (bd.order p).val.val := by
    change ((iso RS simple outsideKeep outer).boundary (order p)).val.val=_
    rw [OpenTanglePrimalShore.boundary,reading,primalDartEquiv_alpha]
    rfl
  have result := ComplementaryShoreKempeNoncrossing.physical_mate_in_opposite_coordinates data keep
    facesTwo (orbitFaceInteriorDual_connected rs geometry.spherical.cubic
      geometry.primalConnected geometry.vertexRotationCyclic)
    sphere.primalConnected geometry.spherical geometry.spherical.cubic geometry.vertexRotationCyclic
    connectedOriginal bd outsideKeep complement (order.trans e.boundary) across
    (retained RS simple outsideKeep outer) (e.map c) (e.proper c proper) pair
  let cu := isCubic_vertexSidePortTangle data outsideKeep (retained RS simple outsideKeep outer)
    geometry.spherical.cubic
  have matchingEq : physicalMateInCoordinates (order.trans e.boundary) _ cu
      (e.map c) (e.proper c proper) pair=
      physicalMateInCoordinates order _ cubic c proper pair := by
    funext p
    change order.symm (e.boundary.symm (physicalMate _ cu (e.map c)
      (e.proper c proper) pair (e.boundary (order p))))=_
    rw [L0OriginalMinimumSupply.physical_mate_map e cubic cu c proper pair (order p)]
    simp only [Equiv.symm_apply_apply]
    rfl
  rw [matchingEq] at result
  exact result

end
end Mettapedia.GraphTheory.FourColor.OpenOccurrenceNoncrossing
