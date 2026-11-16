import MettapediaFourColor.NativeFivePortShoreSupport
import MettapediaFourColor.CompleteShoreGluing
import Mettapedia.GraphTheory.FourColor.GoertzelV24RotationTaitPotential

/-!
# Original-source colouring from a native nontrivial cyclic five-cut

Geometry supplies terminal caps and both complete shore inductions. Each
shore supports at least eight of the ten types in a common actual edge
ordering. Their intersection yields full fields agreeing on every cut edge.
The resulting dual Tait colouring integrates to a proper four-colouring of
the original spherical triangulation. No original colouring is assumed.
-/
namespace FourColor.NativeFivePortSourceColouring

open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open GoertzelV24FaceOrbitIncidence GoertzelV24FaceDualConnectedness
open GoertzelV24RotationCutDartDecomposition GoertzelV24TwoEdgeCutMinimality
open GoertzelV24RotationSystemPrimalGraphBacking GoertzelV24VertexSideReassembly
open L0NativeMinimumPerimeter NativeTriangularDual

noncomputable section
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false
attribute [-instance]
  GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype

variable {V : Type} [Fintype V] [DecidableEq V]
  {G : SimpleGraph V} [DecidableRel G.Adj] (rotation : Data G)
  (sphere : SphericalSixStarSupply.Sphere G rotation)
  (degrees : ∀ v, G.degree v = 5 ∨ G.degree v = 6)

local notation "R" => rotation.toRotationSystem
local notation "N" => native rotation sphere
local notation "H" => graph rotation sphere
local notation "D" => data rotation sphere (NativeFiveSixDual.low degrees)
local notation "P" => primalDartEquiv N (simple rotation sphere (NativeFiveSixDual.low degrees))
local instance dualAdj : DecidableRel (H).Adj := NativeFivePortRoles.dualAdj rotation sphere
local notation "RS" => Data.toRotationSystem H D

include sphere degrees in
theorem tait_of_cut (cut : ExactSizedCyclicEdgeCut H 5)
    (large : 6 ≤ Nat.card {f // cut.side f})
    (opposite : 6 ≤ Nat.card {f // ¬ cut.side f}) : RotationSystemTaitColorable RS := by
  have count : Fintype.card (BoundaryDart RS cut.side) = 5 := by
    simpa only [← Nat.card_eq_fintype_card] using
      NativeFiveShorePatch.port_count rotation sphere degrees cut
  let leftOrder : Fin 5 ≃ BoundaryDart RS cut.side := (Fintype.equivFinOfCardEq count).symm
  let rightOrder := leftOrder.trans (CompleteShoreGluing.opposite RS cut.side)
  have leftMany := NativeFivePortShoreSupport.nonterminal
    rotation sphere degrees cut large opposite leftOrder
  have otherLarge : 6 ≤ Nat.card {f // cut.compl.side f} := opposite
  have otherOutside : 6 ≤ Nat.card {f // ¬ cut.compl.side f} := by
    simpa only [ExactSizedCyclicEdgeCut.compl,not_not] using large
  have rightMany := NativeFivePortShoreSupport.nonterminal
    rotation sphere degrees cut.compl otherLarge otherOutside rightOrder
  change 8 ≤ (FivePortSideSupport.kinds RS (fun f => ¬ cut.side f) rightOrder).card at rightMany
  obtain ⟨kind,onLeft,onRight⟩ := FivePortJointSupport.intersect_of_large
    (FivePortSideSupport.kinds RS cut.side leftOrder)
    (FivePortSideSupport.kinds RS (fun f => ¬ cut.side f) rightOrder) (by omega)
  obtain ⟨left,leftWord⟩ := (FivePortSideSupport.mem_kinds RS cut.side leftOrder kind).mp onLeft
  obtain ⟨right,rightWord⟩ :=
    (FivePortSideSupport.mem_kinds RS (fun f => ¬ cut.side f) rightOrder kind).mp onRight
  apply CompleteShoreGluing.glue RS cut.side left right
  intro p
  have first := leftWord (leftOrder.symm p)
  have second := rightWord (leftOrder.symm p)
  simp only [Equiv.apply_symm_apply,rightOrder,Equiv.trans_apply] at first second
  exact first.trans second.symm

include sphere degrees in
theorem original_colourable (tait : RotationSystemTaitColorable RS) : G.Colorable 4 := by
  have original : RotationSystemTaitColorable N :=
    (rotationSystemTaitColorable_iff_of_dartEquiv N RS P (Equiv.refl _)
      (primalDartEquiv_alpha _ _) (fun _ => rfl)).mpr tait
  obtain ⟨colouring,proper⟩ := original
  have connected : (rotationPrimalGraph R).Connected := by
    simpa only [EulerianSimpleColouring.primal] using sphere.connected
  have result := GoertzelV24RotationTaitPotential.colorable_four_of_dualTaitColoring R
    (two rotation sphere) (NativeTriangularDual.connected rotation sphere) connected sphere.euler
    (native_geometry rotation sphere).spherical.cubic colouring proper
  simpa only [EulerianSimpleColouring.primal] using result

include sphere degrees in
theorem colourable_of_cut (cut : ExactSizedCyclicEdgeCut H 5)
    (large : 6 ≤ Nat.card {f // cut.side f})
    (opposite : 6 ≤ Nat.card {f // ¬ cut.side f}) : G.Colorable 4 :=
  original_colourable rotation sphere degrees
    (tait_of_cut rotation sphere degrees cut large opposite)

include sphere degrees in
theorem colourable_of_unfilled (C : cycleGraph 5 ↪g G)
    (unfilled : ¬ ∃ v : V, G.degree v = 5 ∧ ∀ i, G.Adj v (C i)) : G.Colorable 4 := by
  obtain ⟨cut,_,left,right,_,_⟩ :=
    NativeFiveShoreFilling.unfilled_large_shores rotation sphere degrees C unfilled
  exact colourable_of_cut rotation sphere degrees cut (by omega) (by omega)

end
end FourColor.NativeFivePortSourceColouring
