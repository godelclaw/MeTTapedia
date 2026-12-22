import MettapediaFourColor.InwardPortRoles
import MettapediaFourColor.InducedRotationStep

/-!
# Original rotation equations at the two kinds of boundary corner

A port corner retains its precise original direction. At a corner with
no old port the old face step is an original one-step rotation. Both
equations refer to the actual predecessor on the same simple boundary.
-/
namespace FourColor.BoundaryRotationCorners

open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open GoertzelV24FaceOrbitIncidence GoertzelV24FaceDualConnectedness GoertzelV24OrbitFaceWalk
open GoertzelV24RotationCutDartDecomposition L0NativeMinimumPerimeter InducedShoreRotation
open InducedRotationStep PhysicalForkCodeFaces

noncomputable section
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false

variable {V : Type} [Fintype V] [DecidableEq V]
  {G : SimpleGraph V} [DecidableRel G.Adj] (data : Data G) (side : Set V)

def predecessor (boundary : BoundaryCycle data side) (d : (G.induce side).Dart) :
    (G.induce side).Dart := (inducedData data side boundary.outer).toRotationSystem.phi.symm d

theorem predecessor_mem (boundary : BoundaryCycle data side) (d : (G.induce side).Dart)
    (member : d ∈ boundary.walk.darts) :
    predecessor data side boundary d ∈ boundary.walk.darts := by
  rw [boundary.darts] at member ⊢
  have onFace := (mem_faceOrbitDarts_iff _ boundary.root d).mp member
  apply (mem_faceOrbitDarts_iff _ boundary.root _).mpr
  have inverse := dartOrbitFace_phi_eq (inducedData data side boundary.outer).toRotationSystem
    (predecessor data side boundary d)
  rw [predecessor,Equiv.apply_symm_apply] at inverse
  exact inverse.symm.trans onFace

theorem predecessor_end (boundary : BoundaryCycle data side) (d : (G.induce side).Dart) :
    (predecessor data side boundary d).snd = d.fst := by
  have step := (inducedData data side boundary.outer).toRotationSystem.vert_phi_eq_vert_alpha
    (predecessor data side boundary d)
  rw [predecessor,Equiv.apply_symm_apply] at step
  exact step.symm

theorem successor_mem (boundary : BoundaryCycle data side) (d : (G.induce side).Dart)
    (member : d ∈ boundary.walk.darts) :
    (inducedData data side boundary.outer).toRotationSystem.phi d ∈ boundary.walk.darts := by
  have onFace := (mem_faceOrbitDarts_iff (inducedData data side boundary.outer)
    boundary.root d).mp (boundary.darts ▸ member)
  have step := dartOrbitFace_phi_eq (inducedData data side boundary.outer).toRotationSystem d
  have next := (mem_faceOrbitDarts_iff (inducedData data side boundary.outer) boundary.root
    ((inducedData data side boundary.outer).toRotationSystem.phi d)).mpr (step.trans onFace)
  exact boundary.darts.symm ▸ next

theorem no_backtrack (boundary : BoundaryCycle data side) (d : (G.induce side).Dart)
    (member : d ∈ boundary.walk.darts) : (predecessor data side boundary d).symm ≠ d := by
  intro same
  have nodup := boundary.cycle.isTrail.edges_nodup
  change (boundary.walk.darts.map SimpleGraph.Dart.edge).Nodup at nodup
  have edges : (predecessor data side boundary d).edge = d.edge := by
    have actual := congrArg SimpleGraph.Dart.edge same
    simpa only [SimpleGraph.Dart.edge_symm] using actual
  have equal := List.inj_on_of_nodup_map nodup
    (predecessor_mem data side boundary d member) member edges
  have ends := predecessor_end data side boundary d
  rw [equal] at ends
  exact d.adj.ne ends.symm

theorem old_port_turn (cubic : data.toRotationSystem.IsCubic)
    (rotation : VertexRotationCyclic data.toRotationSystem)
    (unique : Function.Injective
      (fun p : BoundaryDart data.toRotationSystem (· ∈ side) => p.val.val.fst))
    (boundary : BoundaryCycle data side) (d : (G.induce side).Dart)
    (member : d ∈ boundary.walk.darts) (p : BoundaryDart data.toRotationSystem (· ∈ side))
    (based : d.fst.val = p.val.val.fst) :
    data.toRotationSystem.rho (ambient side d) =
      (ambient side (predecessor data side boundary d)).symm := by
  let e := predecessor data side boundary d
  let b := (ambient side e).symm
  have direction := PortBoundaryOrder.port_direction data side cubic rotation unique boundary p
    d member based
  change ambient side d = data.toRotationSystem.rho p.val.val at direction
  have basedB : b.fst = p.val.val.fst :=
    (congrArg Subtype.val (predecessor_end data side boundary d)).trans based
  have insideB : b.snd ∈ side := e.fst.property
  rcases (cubic3_of data.toRotationSystem cubic rotation).fiber p.val.val b basedB with
    same | same | same
  · have actual := congrArg (fun d : G.Dart => d.snd) same
    have forbidden : p.val.val.snd ∈ side := by
      rw [← actual]
      exact insideB
    exact (p.property forbidden).elim
  · have equal : ambient side e.symm = ambient side d := same.trans direction.symm
    exact (no_backtrack data side boundary d member (ambient_injective side equal)).elim
  · exact (congrArg data.toRotationSystem.rho direction).trans same.symm

theorem old_full_turn (boundary : BoundaryCycle data side) (d : (G.induce side).Dart)
    (noPort : ∀ p : BoundaryDart data.toRotationSystem (· ∈ side), p.val.val.fst ≠ d.fst.val) :
    data.toRotationSystem.rho (ambient side (predecessor data side boundary d).symm) =
      ambient side d := by
  let e := predecessor data side boundary d
  have source : (data.toRotationSystem.rho (ambient side e.symm)).fst = d.fst.val :=
    (data.toRotationSystem.vert_rho _).trans
      (congrArg Subtype.val (predecessor_end data side boundary d))
  have hit : (data.toRotationSystem.rho (ambient side e.symm)).snd ∈ side := by
    by_contra outside
    let p : BoundaryDart data.toRotationSystem (· ∈ side) :=
      ⟨⟨data.toRotationSystem.rho (ambient side e.symm),by
        change (data.toRotationSystem.rho (ambient side e.symm)).fst ∈ side
        rw [source]
        exact d.fst.property⟩,outside⟩
    exact noPort p source
  have step := phi_step data side boundary.outer e hit
  have next : (inducedData data side boundary.outer).toRotationSystem.phi e = d :=
    (inducedData data side boundary.outer).toRotationSystem.phi.apply_symm_apply d
  rw [next] at step
  exact step.symm

end
end FourColor.BoundaryRotationCorners
