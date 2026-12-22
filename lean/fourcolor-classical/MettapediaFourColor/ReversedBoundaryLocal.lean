import MettapediaFourColor.BoundaryRotationCorners

/-!
# Local propagation of a reversed actual boundary

At an old port the new outside retains the entire star. At a new port
the old star was full. The corresponding original cubic rotation
equations propagate membership in one complete new boundary circuit.
-/
namespace FourColor.ReversedBoundaryLocal

open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open GoertzelV24RotationCutDartDecomposition L0NativeMinimumPerimeter InducedShoreRotation
open InducedRotationStep BoundaryRotationCorners PhysicalForkCodeFaces
open GoertzelV24FaceOrbitIncidence GoertzelV24FaceDualConnectedness GoertzelV24OrbitFaceWalk

noncomputable section
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false
attribute [-instance]
  GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype

variable {V : Type} [Fintype V] [DecidableEq V]
  {G : SimpleGraph V} [DecidableRel G.Adj] (data : Data G) (side : Set V)

def OnBoundary (boundary : BoundaryCycle data side) (d : G.Dart) : Prop :=
  ∃ e ∈ boundary.walk.darts, ambient side e = d

theorem third_corner (cubic : data.toRotationSystem.IsCubic)
    (rotation : VertexRotationCyclic data.toRotationSystem)
    (b a g : G.Dart) (based : data.toRotationSystem.vertOf g = data.toRotationSystem.vertOf b)
    (turn : data.toRotationSystem.rho b = a) (notB : g ≠ b) (notA : g ≠ a) :
    data.toRotationSystem.rho g = b := by
  have three := cubic3_of data.toRotationSystem cubic rotation
  rcases three.fiber b g based with same | same | same
  · exact (notB same).elim
  · exact (notA (same.trans turn)).elim
  · exact (congrArg data.toRotationSystem.rho same).trans (three.cube b)

variable
  (sphere : GoertzelV24TwoEdgeCutMinimality.BridgelessSphericalCubicMapData data.toRotationSystem)
  (old : BoundaryCycle data side)
  (noIsolated : ∀ v ∈ side, ∃ w ∈ side, G.Adj v w)
  (uniqueOld : Function.Injective
    (fun p : BoundaryDart data.toRotationSystem (· ∈ side) => p.val.val.fst))

local notation "R" => data.toRotationSystem
local notation "I" => PlanePatchInwardCut.interiorSide data side old

def exteriorSide : Set V := {v | ¬ PlanePatchInwardCut.interiorSide data side old v}

local notation "J" => exteriorSide data side old

include sphere noIsolated uniqueOld in
theorem old_port (new : BoundaryCycle data J) (d : (G.induce side).Dart)
    (member : d ∈ old.walk.darts)
    (p : BoundaryDart R (· ∈ side)) (based : d.fst.val = p.val.val.fst)
    (entered : OnBoundary data J new (ambient side d).symm) :
    OnBoundary data J new (ambient side (predecessor data side old d)).symm := by
  obtain ⟨e,onNew,actual⟩ := entered
  have source : (ambient J e.symm).fst = p.val.val.fst := by
    have target := congrArg (fun d : G.Dart => d.snd) actual
    exact target.trans based
  have hit : ((R).rho (ambient J e.symm)).snd ∈ J := by
    apply BoundaryCycleNeighbours.port_neighbour_not_interior data side old sphere noIsolated
      uniqueOld p
    have adjacent := ((R).rho (ambient J e.symm)).adj
    have basedRho : ((R).rho (ambient J e.symm)).fst = p.val.val.fst :=
      ((R).vert_rho _).trans source
    rwa [basedRho] at adjacent
  have step := phi_step data J new.outer e hit
  refine ⟨(inducedData data J new.outer).toRotationSystem.phi e,
    successor_mem data J new e onNew,?_⟩
  calc
    _ = (R).rho (ambient J e.symm) := step
    _ = (R).rho (ambient side d) := by
      apply congrArg (R).rho
      have reverse := congrArg SimpleGraph.Dart.symm actual
      exact reverse.trans (SimpleGraph.Dart.symm_symm _)
    _ = _ := old_port_turn data side sphere.spherical.cubic sphere.vertexRotationCyclic
      uniqueOld old d member p based

include sphere in
theorem new_port (new : BoundaryCycle data J)
    (uniqueNew : Function.Injective
      (fun p : BoundaryDart data.toRotationSystem (· ∈ J) => p.val.val.fst)) (d : (G.induce side).Dart)
    (member : d ∈ old.walk.darts)
    (noPort : ∀ p : BoundaryDart R (· ∈ side), p.val.val.fst ≠ d.fst.val)
    (p : BoundaryDart R (· ∈ J)) (based : p.val.val.fst = d.fst.val) :
    OnBoundary data J new (ambient side (predecessor data side old d)).symm := by
  let e := predecessor data side old d
  let b := (ambient side e).symm
  have turn : (R).rho b = ambient side d := old_full_turn data side old d noPort
  have endEq := predecessor_end data side old d
  have source : (R).vertOf p.val.val = (R).vertOf b :=
    based.trans (congrArg Subtype.val endEq).symm
  have inside : I p.val.val.snd := by
    exact not_not.mp p.property
  have outsideA : ¬ I (ambient side d).snd :=
    (BoundaryCycleNeighbours.dart_not_interior data side old d member).2
  have outsideB : ¬ I b.snd :=
    (BoundaryCycleNeighbours.dart_not_interior data side old e
      (predecessor_mem data side old d member)).1
  have notB : p.val.val ≠ b := by
    intro equal
    have value := congrArg (fun d : G.Dart => d.snd) equal
    apply outsideB
    rw [← value]
    exact inside
  have notA : p.val.val ≠ ambient side d := by
    intro equal
    have value := congrArg (fun d : G.Dart => d.snd) equal
    apply outsideA
    rw [← value]
    exact inside
  have next : (R).rho p.val.val = b := third_corner data
    sphere.spherical.cubic sphere.vertexRotationCyclic b (ambient side d) p.val.val
    source turn notB notA
  obtain ⟨x,onNew,actual⟩ := PortBoundaryOrder.port_successor data J sphere.spherical.cubic
    sphere.vertexRotationCyclic uniqueNew new p
  refine ⟨x,onNew,?_⟩
  change ambient J x = b
  change ambient J x = (R).rho p.val.val at actual
  exact actual.trans next

include sphere noIsolated uniqueOld in
theorem propagate (new : BoundaryCycle data J)
    (uniqueNew : Function.Injective
      (fun p : BoundaryDart data.toRotationSystem (· ∈ J) => p.val.val.fst))
    (supply : ∀ d ∈ old.walk.darts,
      (∀ p : BoundaryDart R (· ∈ side), p.val.val.fst ≠ d.fst.val) →
        ∃ p : BoundaryDart R (· ∈ J), p.val.val.fst = d.fst.val)
    (d : (G.induce side).Dart) (member : d ∈ old.walk.darts)
    (entered : OnBoundary data J new (ambient side d).symm) :
    OnBoundary data J new (ambient side (predecessor data side old d)).symm := by
  by_cases existsOld : ∃ p : BoundaryDart R (· ∈ side), d.fst.val = p.val.val.fst
  · obtain ⟨p,based⟩ := existsOld
    exact old_port data side sphere old noIsolated uniqueOld new d member p based entered
  · have noPort : ∀ p : BoundaryDart R (· ∈ side), p.val.val.fst ≠ d.fst.val :=
      fun p same => existsOld ⟨p,same.symm⟩
    obtain ⟨p,based⟩ := supply d member noPort
    exact new_port data side sphere old new uniqueNew d member noPort p based

end
end FourColor.ReversedBoundaryLocal
