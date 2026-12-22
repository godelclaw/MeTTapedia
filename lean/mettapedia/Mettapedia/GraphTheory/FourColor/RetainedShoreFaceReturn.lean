import Mettapedia.GraphTheory.FourColor.InducedShoreRotation
import Mettapedia.GraphTheory.FourColor.OpenTangleVertexSideReturn

/-! # Suppressing boundary stubs preserves actual retained facial return

The capped vertex shore retains boundary half-darts as fixed points of
its edge involution. Taking first return to its internal darts gives
exactly the face permutation of the retained edge rotation, in explicit
dart coordinates. This is an equality of permutations and their face
relations, independent of any colouring or favourable boundary choice.
-/

namespace Mettapedia.GraphTheory.FourColor.RetainedShoreFaceReturn

open Equiv Equiv.Perm _root_.SimpleGraph SimpleGraphDartRotation
open GoertzelV24RotationCutDartDecomposition GoertzelV24RetainedRegionBoundaryOrder
open GoertzelV24OrderedCutFaceReturnProfile PermutationFirstReturnRestriction
open GoertzelV24FaceDualConnectedness GoertzelV24FaceOrbitIncidence
open InducedShoreRotation

noncomputable section
attribute [local instance] Classical.propDecidable
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

variable {V : Type} [Fintype V] [DecidableEq V]
    {G : _root_.SimpleGraph V} [DecidableRel G.Adj]
    (data : Data G) (side : Set V)

local instance graphEdges : Fintype G.edgeSet := G.fintypeEdgeSet

/-- The retained edge and internal vertex-shore dart coordinates agree. -/
def internalEquiv : LiteralDart data side ≃ InternalDart data.toRotationSystem (· ∈ side) where
  toFun d :=
    ⟨⟨d.val, ((mem_keep_dart side d.val).mp d.property).1⟩,
      ((mem_keep_dart side d.val).mp d.property).2⟩
  invFun d := ⟨d.val.val, (mem_keep_dart side _).mpr ⟨d.val.property, d.property⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The capped involution is the internal flip extended by fixed stubs. -/
theorem capped_alpha_eq_extension :
    retainedCappedAlpha data.toRotationSystem (· ∈ side) =
      Equiv.Perm.ofSubtype (internalAlpha data.toRotationSystem (· ∈ side)) := by
  apply Equiv.ext
  intro a
  by_cases inside : a.val.snd ∈ side
  · rw [Equiv.Perm.ofSubtype_apply_of_mem (internalAlpha data.toRotationSystem (· ∈ side)) inside]
    apply Subtype.ext
    exact retainedCappedAlpha_apply_internal data.toRotationSystem (· ∈ side) a inside
  · rw [Equiv.Perm.ofSubtype_apply_of_not_mem (internalAlpha data.toRotationSystem (· ∈ side)) inside]
    exact retainedCappedAlpha_apply_boundary data.toRotationSystem (· ∈ side) a inside

variable (outer : LiteralDart data side)

/-- Internal edge reversal uses the same actual darts in both coordinates. -/
theorem alpha_eq :
    internalAlpha data.toRotationSystem (· ∈ side) =
      (internalEquiv data side).permCongr (literal data side outer).alpha := by
  apply Equiv.ext
  intro a
  obtain ⟨d, rfl⟩ := (internalEquiv data side).surjective a
  rw [Equiv.permCongr_apply, Equiv.symm_apply_apply]
  apply Subtype.ext
  apply Subtype.ext
  apply SimpleGraph.Dart.ext
  rfl

/-- Vertex first return commutes with the exact internal-dart coordinates. -/
theorem rho_return_eq :
    nextHitPerm (retainedRho data.toRotationSystem (· ∈ side))
        (fun a => a.val.snd ∈ side) =
      (internalEquiv data side).permCongr (literal data side outer).rho := by
  apply Equiv.ext
  intro a
  have marks (x : RetainedDart data.toRotationSystem (· ∈ side)) :
      data.toRotationSystem.edgeOf x.val ∈ keep side ↔ x.val.snd ∈ side := by
    change (⟨x.val.edge, x.val.edge_mem⟩ : G.edgeSet) ∈ keep side ↔ x.val.snd ∈ side
    rw [mem_keep_dart]
    exact ⟨And.right, fun h => ⟨x.property, h⟩⟩
  have mapped := nextHit_map (retainedRho data.toRotationSystem (· ∈ side))
    data.toRotationSystem.rho Subtype.val (fun _ => rfl)
    (fun a => a.val.snd ∈ side)
    (fun d => data.toRotationSystem.edgeOf d ∈ keep side) marks a
  apply Subtype.ext
  apply Subtype.ext
  change ((nextHitPerm (retainedRho data.toRotationSystem (· ∈ side))
    (fun a => a.val.snd ∈ side) a).val).val =
      ((literal data side outer).rho ((internalEquiv data side).symm a)).val
  exact mapped.symm

/-- Suppressing fixed boundary stubs gives precisely the retained face
permutation, with its orientation fixed by the original rotations. -/
theorem face_return_eq :
    nextHitPerm (retainedCappedFacePerm data.toRotationSystem (· ∈ side))
        (fun a => a.val.snd ∈ side) =
      (internalEquiv data side).permCongr (literal data side outer).phi := by
  change nextHitPerm (retainedCappedFacePerm data.toRotationSystem (· ∈ side))
    (fun a => data.toRotationSystem.vertOf (data.toRotationSystem.alpha a.val) ∈ side) = _
  rw [retainedCappedFacePerm, capped_alpha_eq_extension]
  have product := nextHitPerm_mul_ofSubtype
    (retainedRho data.toRotationSystem (· ∈ side))
    (fun a => data.toRotationSystem.vertOf (data.toRotationSystem.alpha a.val) ∈ side)
    (internalAlpha data.toRotationSystem (· ∈ side))
  rw [product]
  apply Equiv.ext
  intro a
  change nextHitPerm (retainedRho data.toRotationSystem (· ∈ side))
    (fun a => a.val.snd ∈ side) (internalAlpha data.toRotationSystem (· ∈ side) a) = _
  rw [rho_return_eq data side outer, alpha_eq data side outer]
  change (internalEquiv data side)
    ((literal data side outer).rho
      ((literal data side outer).alpha ((internalEquiv data side).symm a))) = _
  rfl

/-- Internal darts share a retained facial cycle exactly when their capped
vertex-shore representatives shared one before stub suppression. -/
theorem same_face_iff (d e : LiteralDart data side) :
    (literal data side outer).phi.SameCycle d e ↔
      (retainedCappedFacePerm data.toRotationSystem (· ∈ side)).SameCycle
        (internalEquiv data side d).val (internalEquiv data side e).val := by
  have restricted := nextHitPerm_sameCycle_iff
    (retainedCappedFacePerm data.toRotationSystem (· ∈ side))
    (fun a => a.val.snd ∈ side) (internalEquiv data side d) (internalEquiv data side e)
  rw [face_return_eq data side outer] at restricted
  exact (permCongr_sameCycle_iff (internalEquiv data side)
    (literal data side outer).phi d e).symm.trans restricted

/-- Every boundary port reaches an internal incidence at its own original
vertex on the same capped face. No colouring or favourable incidence is
supplied: cyclic stars and absence of isolated side vertices force one. -/
theorem port_reaches_internal
    (rotation : VertexRotationCyclic data.toRotationSystem)
    (noIsolated : ∀ v ∈ side, ∃ w ∈ side, G.Adj v w)
    (port : BoundaryDart data.toRotationSystem (· ∈ side)) :
    ∃ i : InternalDart data.toRotationSystem (· ∈ side),
      (retainedCappedFacePerm data.toRotationSystem (· ∈ side)).SameCycle port.val i.val ∧
      data.toRotationSystem.vertOf i.val.val =
        data.toRotationSystem.vertOf port.val.val := by
  let v := data.toRotationSystem.vertOf port.val.val
  obtain ⟨w, inSide, adjacent⟩ := noIsolated v port.val.property
  let internal : InternalDart data.toRotationSystem (· ∈ side) :=
    ⟨⟨⟨(v, w), adjacent⟩, port.val.property⟩, inSide⟩
  have star : (retainedRho data.toRotationSystem (· ∈ side)).SameCycle port.val internal.val := by
    apply Equiv.Perm.sameCycle_subtypePerm.mpr
    exact rotation _ _ rfl
  by_contra absent
  have boundaryOnly (x : RetainedDart data.toRotationSystem (· ∈ side))
      (onFace : (retainedCappedFacePerm data.toRotationSystem (· ∈ side)).SameCycle port.val x)
      (sameVertex : data.toRotationSystem.vertOf x.val = v) :
      data.toRotationSystem.vertOf (data.toRotationSystem.alpha x.val) ∉ side := by
    intro inside
    exact absent ⟨⟨x, inside⟩, onFace, sameVertex⟩
  have bases (n : Nat) : data.toRotationSystem.vertOf
      (((retainedRho data.toRotationSystem (· ∈ side)) ^ n) port.val).val = v := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [pow_succ', Perm.mul_apply]
      change data.toRotationSystem.vertOf
        (data.toRotationSystem.rho
          (((retainedRho data.toRotationSystem (· ∈ side)) ^ n) port.val).val) = v
      rw [data.toRotationSystem.vert_rho]
      exact ih
  have onFace (n : Nat) :
      (retainedCappedFacePerm data.toRotationSystem (· ∈ side)).SameCycle port.val
        (((retainedRho data.toRotationSystem (· ∈ side)) ^ n) port.val) := by
    induction n with
    | zero => exact .refl _ _
    | succ n ih =>
      let x := ((retainedRho data.toRotationSystem (· ∈ side)) ^ n) port.val
      have fixed := retainedCappedAlpha_apply_boundary data.toRotationSystem (· ∈ side) x
        (boundaryOnly x ih (bases n))
      have step : retainedCappedFacePerm data.toRotationSystem (· ∈ side) x =
          retainedRho data.toRotationSystem (· ∈ side) x := by
        rw [retainedCappedFacePerm, Perm.mul_apply, fixed]
      have next : (retainedCappedFacePerm data.toRotationSystem (· ∈ side)).SameCycle x
          (retainedCappedFacePerm data.toRotationSystem (· ∈ side) x) := ⟨1, by simp⟩
      have reached := ih.trans next
      rw [step] at reached
      simpa only [pow_succ', Perm.mul_apply] using reached
  obtain ⟨n, equal⟩ := star.exists_nat_pow_eq
  have reached := onFace n
  rw [equal] at reached
  exact absent ⟨internal, reached, rfl⟩

/-- Connected complementary induced shores of a spherical source expose
all their stubs on one capped face. Cofaciality is supplied by the planar
bond theorem, rather than assumed for the suppressed rotation. -/
theorem capped_ports_cofacial
    (sphere : GoertzelV24TwoEdgeCutMinimality.BridgelessSphericalCubicMapData data.toRotationSystem)
    (connected : (G.induce side).Connected)
    (complement : (G.induce {v | v ∉ side}).Connected)
    (b c : BoundaryDart data.toRotationSystem (· ∈ side)) :
    (retainedCappedFacePerm data.toRotationSystem (· ∈ side)).SameCycle b.val c.val := by
  let deleted := Finset.univ.filter fun v : V => v ∉ side
  have keepEq : GoertzelV24DeletedRegionRotationSplice.deletedRegionKeep deleted =
      (fun v => v ∈ side) := by
    funext v
    apply propext
    change v ∉ deleted ↔ v ∈ side
    simp [deleted]
  have keptSet : {v | GoertzelV24DeletedRegionRotationSplice.deletedRegionKeep deleted v} =
      side := by
    ext v
    change GoertzelV24DeletedRegionRotationSplice.deletedRegionKeep deleted v ↔ v ∈ side
    rw [keepEq]
  have removedSet : {v | ¬ GoertzelV24DeletedRegionRotationSplice.deletedRegionKeep deleted v} =
      {v | v ∉ side} := by
    ext v
    change ¬ GoertzelV24DeletedRegionRotationSplice.deletedRegionKeep deleted v ↔ v ∉ side
    rw [keepEq]
  have two := GoertzelV24BridgelessFaceTwoSided.orbitFacesTwoSided_of_edgeBridgeFree
    data.toRotationSystem sphere.spherical sphere.primalConnected
    sphere.vertexRotationCyclic sphere.edgeBridgeFree
  have sourceConnected : G.Connected := by
    simpa only [GoertzelV24SimpleGraphFaceDualConnectedness.rotationPrimalGraph_toRotationSystem_eq]
      using sphere.primalConnected
  have all : ∀ (root : RetainedDart data.toRotationSystem
      (GoertzelV24DeletedRegionRotationSplice.deletedRegionKeep deleted))
      (p q : BoundaryDart data.toRotationSystem
        (GoertzelV24DeletedRegionRotationSplice.deletedRegionKeep deleted)),
      (retainedCappedFacePerm data.toRotationSystem
        (GoertzelV24DeletedRegionRotationSplice.deletedRegionKeep deleted)).SameCycle
          p.val q.val := by
    intro root p q
    have face := OpenTangleVertexSideReturn.ports_cofacial_of_planarBond data deleted root
      sphere.spherical two sourceConnected sphere.vertexRotationCyclic
      (by rw [keptSet]; exact connected)
      (by rw [removedSet]; exact complement) p q
    rw [OpenTangleVertexSideReturn.face_perm data.toRotationSystem _ root]
    exact (permCongr_sameCycle_iff
      (retainedDartEquivInternalSumBoundary data.toRotationSystem _).symm
      _ (.inr p) (.inr q)).mpr face
  rw [keepEq] at all
  exact all b.val b c

/-- Every cut port is incident with one actual canonical simple facial
cycle of the induced shore. Its dart sequence and complete edge support
are retained, and each port incidence has its original ambient vertex.
The reference port selects a root only; no cofaciality premise is added. -/
theorem port_boundary_cycle_on_face
    (sphere : GoertzelV24TwoEdgeCutMinimality.BridgelessSphericalCubicMapData data.toRotationSystem)
    (connected : (G.induce side).Connected)
    (complement : (G.induce {v | v ∉ side}).Connected)
    (cyclic : HasCycleOnSide G (fun v => v ∈ side))
    (paths : ∀ d : (G.induce side).Dart,
      ((G.induce side).deleteEdges {d.edge}).Reachable d.fst d.snd)
    (reference : BoundaryDart data.toRotationSystem (· ∈ side)) :
    ∃ root : (G.induce side).Dart,
      ∃ p : (G.induce side).Walk root.fst root.fst,
        p.IsCycle ∧ p.darts = GoertzelV24OrbitFaceWalk.faceOrbitDarts
          (inducedData data side outer) root ∧
        (∀ port : BoundaryDart data.toRotationSystem (· ∈ side),
          (retainedCappedFacePerm data.toRotationSystem (· ∈ side)).SameCycle port.val
            (internalEquiv data side ((dartEquiv data side).symm root)).val) ∧
        (∀ port : BoundaryDart data.toRotationSystem (· ∈ side),
          ∃ d ∈ p.darts, d.fst.val = port.val.val.fst) ∧
        (∀ edge : (G.induce side).edgeSet,
          edge.val ∈ p.edges ↔ edge ∈ orbitFaceBoundary
            (inducedData data side outer).toRotationSystem
            (dartOrbitFace (inducedData data side outer).toRotationSystem root)) := by
  have noIsolated := no_isolated_of_connected_cycle side connected cyclic
  obtain ⟨i₀, fromReference, _⟩ :=
    port_reaches_internal data side sphere.vertexRotationCyclic noIsolated reference
  let first := (internalEquiv data side).symm i₀
  let root := dartEquiv data side first
  obtain ⟨p, cycle, darts, edges⟩ :=
    rooted_cycle data side outer sphere connected cyclic paths root
  refine ⟨root, p, cycle, darts, ?_, ?_, edges⟩
  · intro port
    have reached := (capped_ports_cofacial data side sphere connected complement port reference).trans
      fromReference
    simpa only [root, first, Equiv.symm_apply_apply, Equiv.apply_symm_apply] using reached
  intro port
  obtain ⟨i, fromPort, vertex⟩ :=
    port_reaches_internal data side sphere.vertexRotationCyclic noIsolated port
  let last := (internalEquiv data side).symm i
  have capped : (retainedCappedFacePerm data.toRotationSystem (· ∈ side)).SameCycle
      i₀.val i.val := fromReference.symm.trans
        ((capped_ports_cofacial data side sphere connected complement reference port).trans fromPort)
  have literalFace : (literal data side outer).phi.SameCycle first last := by
    apply (same_face_iff data side outer first last).mpr
    simpa only [first, last, Equiv.apply_symm_apply] using capped
  have inducedFace := (RotationSystemExactTransport.sameFace_iff
    (literal data side outer) (inducedData data side outer).toRotationSystem
    (dartEquiv data side) (dart_alpha data side outer) (dart_rho data side outer)
    first last).mp literalFace
  refine ⟨dartEquiv data side last, ?_, ?_⟩
  · rw [darts]
    exact (GoertzelV24OrbitFaceWalk.mem_faceOrbitDarts_iff _ root _).mpr
      (Quotient.sound inducedFace.symm)
  · exact vertex

/-- The port-bearing canonical cycle, forgetting only the additional
root-face observation retained by `port_boundary_cycle_on_face`. -/
theorem port_boundary_cycle
    (sphere : GoertzelV24TwoEdgeCutMinimality.BridgelessSphericalCubicMapData data.toRotationSystem)
    (connected : (G.induce side).Connected)
    (complement : (G.induce {v | v ∉ side}).Connected)
    (cyclic : HasCycleOnSide G (fun v => v ∈ side))
    (paths : ∀ d : (G.induce side).Dart,
      ((G.induce side).deleteEdges {d.edge}).Reachable d.fst d.snd)
    (reference : BoundaryDart data.toRotationSystem (· ∈ side)) :
    ∃ root : (G.induce side).Dart,
      ∃ p : (G.induce side).Walk root.fst root.fst,
        p.IsCycle ∧ p.darts = GoertzelV24OrbitFaceWalk.faceOrbitDarts
          (inducedData data side outer) root ∧
        (∀ port : BoundaryDart data.toRotationSystem (· ∈ side),
          ∃ d ∈ p.darts, d.fst.val = port.val.val.fst) ∧
        (∀ edge : (G.induce side).edgeSet,
          edge.val ∈ p.edges ↔ edge ∈ orbitFaceBoundary
            (inducedData data side outer).toRotationSystem
            (dartOrbitFace (inducedData data side outer).toRotationSystem root)) := by
  obtain ⟨root, p, cycle, darts, _face, ports, edges⟩ :=
    port_boundary_cycle_on_face data side outer sphere connected complement cyclic paths reference
  exact ⟨root, p, cycle, darts, ports, edges⟩

/-- A nonempty actual cut supplies a boundary port on its chosen side.
This uses the cut's literal endpoint witnesses, independent of colouring. -/
theorem cut_ports_nonempty (cut : SmallCyclicEdgeCut G)
    (positive : 0 < cut.edgeCut.card) :
    Nonempty (BoundaryDart data.toRotationSystem cut.side) := by
  obtain ⟨edge, member⟩ := Finset.card_pos.mp positive
  obtain ⟨u, v, hu, hv, inside, outside⟩ := (cut.hcut_eq edge).mp member
  have different : u ≠ v := fun equal => outside (equal ▸ inside)
  have ends : edge.val = s(u, v) := sym2_eq_mk_of_mem_of_mem_of_ne hu hv different
  have adjacent : G.Adj u v := (SimpleGraph.mem_edgeSet G).mp (ends ▸ edge.property)
  exact ⟨⟨⟨⟨(u, v), adjacent⟩, inside⟩, outside⟩⟩

end
end Mettapedia.GraphTheory.FourColor.RetainedShoreFaceReturn
