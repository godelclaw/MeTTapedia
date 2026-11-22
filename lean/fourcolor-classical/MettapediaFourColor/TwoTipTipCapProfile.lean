import MettapediaFourColor.TwoTipTipCapContinuation

/-!
# The complete source profile of the long tip cap

The cap retains every old shore vertex. Its two tips have degree five,
its hub and extra keep their disk degrees, and every other vertex has
degree five or six. Every actual hub neighbour has degree five: the two
old six-tips lost their outside sectors, while every other hub neighbour
is one of the source's prescribed degree-five petals.
-/
namespace FourColor.TwoTipTipCapProfile

open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open GoertzelV24FaceOrbitIncidence GoertzelV24FaceDualConnectedness EulerianSphere

noncomputable section
attribute [local instance] Classical.propDecidable
attribute [local instance] GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
attribute [-instance] GoertzelV24SeamFaceArcPartition.hitPointFintype
set_option backward.isDefEq.respectTransparency false

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  (N : TwoTipFourRecognition.Form G)
  (shared : TwoTipRepeatedExtraCut.extra N = TwoTipRepeatedExtraCut.otherExtra N)
  (positive : 1 ≤ N.k) (proper : N.k ≤ 3)
  (side : OrbitFace N.rotation.toRotationSystem → Prop)
  (cut : NativeFaceSideRotation.Cut N.rotation.toRotationSystem side
    (FourCycleNativeDisk.cut (TwoTipRepeatedExtraShores.cycle N shared positive proper)))

local instance : DecidableEq (NativeFaceSideRotation.Vertex N.rotation.toRotationSystem side) :=
  Subtype.instDecidableEq
local instance : DecidableEq (EulerianDartDeletion.Edge N.rotation.toRotationSystem
    (NativeFaceSideRotation.keep N.rotation.toRotationSystem side)) := Subtype.instDecidableEq

local notation "C" => TwoTipRepeatedExtraShores.cycle N shared positive proper
local notation "R" => FourCycleNativeDisk.raw N.rotation (C) side cut
local notation "D" => FourCycleNativeDisk.disk N.rotation N.sphere (C) side cut
local notation "simple" => FourCycleNativeDisk.simple N.rotation (C) side cut
local notation "four" => FourCycleFilledShore.four N.rotation N.sphere (C) side cut
local notation "ports" => FourCycleOrderedFillings.ports N.rotation (C) side cut
local notation "boundaryPorts" => FourCycleOrderedFillings.boundary_ports
  N.rotation N.sphere (C) side cut
local notation "edges" => FourCycleOrderedFillings.port_edges N.rotation N.sphere (C) side cut
local notation "S" => TwoTipTipCapContinuation.cap N shared positive proper side cut
local notation "P" => TwoTipTipCapContinuation.point N shared positive proper side cut

theorem boundary_degrees :
    degree (S) (P (ports 0)) = degree (R) (ports 0) ∧
    degree (S) (P (ports 1)) = 5 ∧
    degree (S) (P (ports 2)) = degree (R) (ports 2) ∧
    degree (S) (P (ports 3)) = 5 :=
  QuadrilateralTipCapFrame.boundary_degrees (R) (D) simple four ports boundaryPorts edges
    (TwoTipShoreTipDegrees.first_tip N shared positive proper side cut)
    (TwoTipShoreTipDegrees.second_tip N shared positive proper side cut)

set_option maxHeartbeats 1000000 in
-- Compare the full nested retained carriers of the cap and disk.
theorem ordinary (v : NativeQuadrilateralFilling.Vertex (R) (D) simple four
    (QuadrilateralDiagonalPorts.outerDart (R) ports boundaryPorts 0))
    (notHub : v ≠ P (ports 0)) (notExtra : v ≠ P (ports 2)) :
    degree (S) v = 5 ∨ degree (S) v = 6 := by
  obtain ⟨w,rfl⟩ := QuadrilateralFillingDegrees.point_surjective (R) (D) simple four
    ports boundaryPorts 0 v
  obtain ⟨_a,b,_c,d⟩ := boundary_degrees N shared positive proper side cut
  dsimp only [TwoTipTipCapContinuation.point] at *
  by_cases atBoundary : ∃ i, ports i = w
  · obtain ⟨i,rfl⟩ := atBoundary
    fin_cases i
    · exact (notHub rfl).elim
    · exact Or.inl b
    · exact (notExtra rfl).elim
    · exact Or.inl d
  · have off : ∀ i, ports i ≠ w := fun i same => atBoundary ⟨i,same⟩
    have bounds := TwoTipHubCapAdmission.interior N shared positive proper side cut w off
    have count := QuadrilateralFillingDegrees.degree (R) (D) simple four ports boundaryPorts
      edges 0 w
    simp only [off,ite_false,Nat.add_zero] at count
    have old : degree (R) w = 5 ∨ degree (R) w = 6 := by omega
    exact old.imp (fun same => count.trans same) (fun same => count.trans same)

omit shared positive proper side cut in
theorem active_neighbour (v : V) (adjacent : G.Adj N.d.fst v)
    (first : v ≠ TwoTipRepeatedExtraCut.first N)
    (second : v ≠ TwoTipRepeatedExtraCut.second N) : G.degree v = 5 := by
  let _ : G.LocallyFinite := fun v => Subtype.fintype (fun w => G.Adj v w)
  have arity : G.degree N.d.fst = 10 :=
    (G.degree_instance_independent _ _ _).trans N.arity
  obtain ⟨i,atRim⟩ := WheelNeighborhood.covers N.rotation N.d N.sphere.cyclic arity adjacent
  change PuncturedStarReturns.rim N.rotation N.d i = v at atRim
  have notZero : i ≠ 0 := fun same => first (atRim.symm.trans
    (congrArg (PuncturedStarReturns.rim N.rotation N.d) same))
  have notTip : i ≠ TwoTipFourIndices.tip N.k N.bound := fun same => second
    (atRim.symm.trans (congrArg (PuncturedStarReturns.rim N.rotation N.d) same))
  obtain ⟨p,slot⟩ := TwoTipFourIndices.slot_covers N.k N.bound i notZero notTip
  have five := N.active_five p
  rw [slot,atRim] at five
  exact (G.degree_instance_independent v _ _).trans five

set_option maxHeartbeats 1000000 in
-- The whole old-vertex equivalence is nested inside the constructed cap.
theorem hub_neighbours (v : NativeQuadrilateralFilling.Vertex (R) (D) simple four
    (QuadrilateralDiagonalPorts.outerDart (R) ports boundaryPorts 0))
    (adjacent : (rotationPrimalGraph (S)).Adj (P (ports 0)) v) : degree (S) v = 5 := by
  obtain ⟨w,rfl⟩ := QuadrilateralFillingDegrees.point_surjective (R) (D) simple four
    ports boundaryPorts 0 v
  have whole := (QuadrilateralFillingDegrees.adjacent (R) (D) simple four ports boundaryPorts
    edges 0 (ports 0) w).mp adjacent
  have old : (rotationPrimalGraph (R)).Adj (ports 0) w := by
    rcases whole with old | ⟨impossible,_⟩ | ⟨impossible,_⟩
    · exact old
    · exact ((by decide : (0 : Fin 4) ≠ 3) ((ports).injective impossible)).elim
    · exact ((by decide : (0 : Fin 4) ≠ 1) ((ports).injective impossible)).elim
  obtain ⟨_a,b,_c,d⟩ := boundary_degrees N shared positive proper side cut
  by_cases atBoundary : ∃ i, ports i = w
  · obtain ⟨i,rfl⟩ := atBoundary
    fin_cases i
    · exact (old.ne rfl).elim
    · exact b
    · exact ((by decide : ¬ (cycleGraph 4).Adj 0 2) ((edges 0 2).mp old)).elim
    · exact d
  · have off : ∀ i, ports i ≠ w := fun i same => atBoundary ⟨i,same⟩
    have actual : G.Adj N.d.fst w.val := by
      obtain ⟨a,source,target⟩ := old
      have source' := congrArg Subtype.val source
      have target' := congrArg Subtype.val target
      change a.val.fst = N.d.fst at source'
      change a.val.snd = w.val at target'
      simpa only [source',target'] using a.val.adj
    have five := active_neighbour N w.val actual
      (fun same => off 1 (Subtype.ext same.symm))
      (fun same => off 3 (Subtype.ext same.symm))
    have interiorCount := FourCycleNativeDisk.interior_degree N.rotation N.sphere
      (C) side cut w (by
        intro member
        obtain ⟨i,_,same⟩ := Finset.mem_image.mp member
        exact off i (Subtype.ext same))
    have count := QuadrilateralFillingDegrees.degree (R) (D) simple four ports boundaryPorts
      edges 0 w
    simp only [off,ite_false,Nat.add_zero] at count
    have original : degree (R) w = 5 := interiorCount.trans five
    exact count.trans original

end
end FourColor.TwoTipTipCapProfile
