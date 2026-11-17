import MettapediaFourColor.BalancedFivePeeling
import MettapediaFourColor.TwoPortCutMove
import MettapediaFourColor.InwardPortRoles

/-!
# Nonterminal five-cut ports are independent under the joint budget

Two adjacent ports could move to the opposite shore while preserving
the exact five-cut and both cycle witnesses. The two original shore
sizes would then differ by two, contradicting the proved count modulo
ten. All vertices, edges and inward cycle witnesses are retained.
-/
namespace FourColor.BalancedFivePorts

open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open GoertzelV24FaceDualConnectedness GoertzelV24FaceOrbitIncidence
open GoertzelV24TwoEdgeCutMinimality GoertzelV24CubicSmallBoundaryCycle
open GoertzelV24RotationCutDartDecomposition
open L0NativeMinimumPerimeter NativeShoreGraphPatch PlanePatchCurvature

noncomputable section
attribute [local instance] Classical.propDecidable
attribute [-instance]
  GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype
set_option backward.isDefEq.respectTransparency false

variable {V : Type} [Fintype V] [DecidableEq V]
  {G : SimpleGraph V} [DecidableRel G.Adj] (data : Data G)

theorem not_interior (cut : ExactSizedCyclicEdgeCut G 5)
    (boundary : BoundaryCycle data {v | cut.side v})
    (p : BoundaryDart data.toRotationSystem cut.side) :
    ¬ PlanePatchInwardCut.interiorSide data _ boundary p.val.val.fst := by
  obtain ⟨d,onWalk,based⟩ := boundary.ports p
  rw [← based]
  exact BoundaryCycleNeighbours.boundary_not_interior data _ boundary d.fst
    (BoundaryCycleNeighbours.support_boundary data _ boundary d.fst
      (boundary.walk.dart_fst_mem_support_of_mem_darts onWalk))

theorem port_edge (cut : ExactSizedCyclicEdgeCut G 5)
    (p : BoundaryDart data.toRotationSystem cut.side) :
    ∃ e ∈ cut.edgeCut, p.val.val.fst ∈ e.val := by
  let e : G.edgeSet := ⟨p.val.val.edge,p.val.val.edge_mem⟩
  refine ⟨e,(cut.hcut_eq e).mpr ?_,Sym2.mem_mk_left _ _⟩
  exact ⟨p.val.val.fst,p.val.val.snd,Sym2.mem_mk_left _ _,Sym2.mem_mk_right _ _,
    p.val.property,p.property⟩

variable (sphere : BridgelessSphericalCubicMapData data.toRotationSystem)
  (cyclic : CyclicallyFiveEdgeConnected G)
  (periods : ∀ d, 5 ≤ (data.toRotationSystem.faceOrbit d).card)
  (budget : BalancedFivePeeling.Budget data)

include sphere cyclic periods budget in
theorem nonadjacent (cut : ExactSizedCyclicEdgeCut G 5)
    (large : 6 ≤ Nat.card {v // cut.side v})
    (opposite : 6 ≤ Nat.card {v // ¬ cut.side v})
    (p q : BoundaryDart data.toRotationSystem cut.side) :
    ¬ G.Adj p.val.val.fst q.val.val.fst := by
  intro adjacent
  obtain ⟨⟨boundary⟩,_⟩ := BalancedFiveShore.boundaries data sphere cyclic cut
  let u := p.val.val.fst
  let v := q.val.val.fst
  let removed := TwoPortCutMove.removedSide cut.side u v
  have notU := not_interior data cut boundary p
  have notV := not_interior data cut boundary q
  have inside : HasCycleOnSide G removed := by
    apply (BalancedFiveShore.interior_cycle data sphere cyclic periods cut boundary large).mono
    intro x inner
    refine ⟨⟨inner.choose,?_⟩,?_⟩
    · intro same
      apply notU
      change PlanePatchInwardCut.interiorSide data _ boundary u
      rw [← same]
      exact inner
    · intro same
      apply notV
      change PlanePatchInwardCut.interiorSide data _ boundary v
      rw [← same]
      exact inner
  have outside : HasCycleOnSide G (fun x => ¬ removed x) :=
    cut.houtside_cycle.mono (fun _ old moved => old moved.1.1)
  have regular : G.IsRegularOfDegree 3 := by
    intro v
    exact (G.degree_instance_independent v _ _).trans
      (NativeCubicMinimumShore.regular data sphere v)
  have count := TwoPortCutMove.boundary_card cut
    (BalancedFiveShore.matching data sphere cyclic cut) adjacent
    p.val.property q.val.property (regular _) (regular _)
    (port_edge data cut p) (port_edge data cut q)
  let moved : ExactSizedCyclicEdgeCut G 5 := {
    edgeCut := crossingEdgeFinset G removed
    side := removed
    hcut_eq := mem_crossingEdgeFinset_iff removed
    hcard_eq := count
    hinside_cycle := inside
    houtside_cycle := outside }
  let inclusion : {x // ¬ cut.side x} → {x // ¬ moved.side x} :=
    fun x => ⟨x.val,fun kept => x.property kept.1.1⟩
  have injective : Function.Injective inclusion := by
    intro x y same
    exact Subtype.ext (congrArg (fun x : {x // ¬ moved.side x} => x.val) same)
  have outsideCount := Fintype.card_le_of_injective inclusion injective
  simp only [← Nat.card_eq_fintype_card] at outsideCount
  have movedOutside : 6 ≤ Nat.card {x // ¬ moved.side x} := by omega
  obtain ⟨n,oldCount⟩ :=
    BalancedFivePeeling.size_mod_ten data sphere cyclic periods budget cut opposite
  obtain ⟨m,newCount⟩ :=
    BalancedFivePeeling.size_mod_ten data sphere cyclic periods budget moved movedOutside
  have changeCount := TwoPortCutMove.removed_card cut.side adjacent.ne p.val.property q.val.property
  change Nat.card {x // moved.side x} + 2 = Nat.card {x // cut.side x} at changeCount
  omega

end
end FourColor.BalancedFivePorts
