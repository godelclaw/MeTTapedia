import MettapediaFourColor.ReferenceRotationRealization
import Mettapedia.GraphTheory.FourColor.DualTruncateMapGeometry
import FourColor.Orbit

/-! # The source class and strict minimality in the reference realization

Reference connectedness, exact Euler arithmetic and bridgelessness give the
physical spherical cubic map class on the same darts. Vertex decrease in
this class is sufficient for the reference's minimality hypothesis.
Endpoint simplicity and the cyclic-five and occurrence bridges remain separate.
-/

namespace FourColor.ReferenceRotationRealization

open Equiv Equiv.Perm Hypermap
open Mettapedia.GraphTheory.FourColor
open GoertzelV24FaceDualConnectedness GoertzelV24FaceOrbitIncidence
open GoertzelV24OrbitFaceCurvatureBulk GoertzelV24OrbitFaceTwoSided
open GoertzelV24TwoEdgeCutMinimality

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

variable {D : Type} [Fintype D] [DecidableEq D] (G : Hypermap D)
  (plain : G.Plain) (loopless : G.Loopless) (point : D)

local instance primalAdj : DecidableRel
    (rotationPrimalGraph (rotation G plain loopless point)).Adj := Classical.decRel _

omit [Fintype D] [DecidableEq D] in
theorem orbitMk_node (d : D) : orbitMk G.node (G.node d) = orbitMk G.node d :=
  Quotient.sound ⟨-1, by simp⟩

theorem clink_reachable {d e : D} (step : G.Clink d e) :
    (rotationPrimalGraph (rotation G plain loopless point)).Reachable
      (orbitMk G.node d) (orbitMk G.node e) := by
  rcases step with equal | equal
  · rw [equal, orbitMk_node G]
  · have adjacent : (rotationPrimalGraph (rotation G plain loopless point)).Adj
        (orbitMk G.node d) (orbitMk G.node (G.edge d)) := ⟨d, rfl, rfl⟩
    have last : G.edge d = G.node e := by
      rw [← equal]
      exact (plain.node_face d).symm
    simpa only [last, orbitMk_node G] using adjacent.reachable

theorem primal_connected (connected : G.Connected) :
    (rotationPrimalGraph (rotation G plain loopless point)).Connected := by
  let : Nonempty (Orbit G.node) := ⟨orbitMk G.node point⟩
  constructor
  intro u v
  induction u using Quotient.inductionOn with
  | h d =>
    induction v using Quotient.inductionOn with
    | h e =>
      have path := G.connected_clink connected d e
      induction path with
      | refl => exact .rfl
      | tail _ step ih => exact ih.trans (clink_reachable G plain loopless point step)

theorem euler (planar : G.Planar) (connected : G.Connected) :
    (Fintype.card (Orbit G.node) : Int) - Fintype.card (Orbit G.edge) +
      Fintype.card (OrbitFace (rotation G plain loopless point)) = 2 := by
  have exactEuler := G.evenGenus
  change 2 * G.compCount + Nat.card D =
    2 * G.genus + (cycleCount G.edge + (cycleCount G.node + cycleCount G.face)) at exactEuler
  have vertices : cycleCount G.node = Fintype.card (Orbit G.node) := Nat.card_eq_fintype_card
  have edges : cycleCount G.edge = Fintype.card (Orbit G.edge) := Nat.card_eq_fintype_card
  have faces : cycleCount G.face =
      Fintype.card (OrbitFace (rotation G plain loopless point)) := by
    have transport : Nat.card (Orbit ((rotation G plain loopless point).phi)) =
        Nat.card (Orbit G.face) :=
      congrArg (fun f : Perm D => Nat.card (Orbit f)) (phi_eq_face G plain loopless point)
    exact transport.symm.trans Nat.card_eq_fintype_card
  have darts := (rotation G plain loopless point).card_darts_eq_twice_card_edges
  change Fintype.card D = 2 * Fintype.card (Orbit G.edge) at darts
  rw [show G.genus = 0 from planar, show G.compCount = 1 from connected,
    vertices, edges, faces, Nat.card_eq_fintype_card] at exactEuler
  omega

theorem faces_two_sided (bridgeless : G.Bridgeless) :
    OrbitFacesTwoSided (rotation G plain loopless point) := by
  intro d equal
  have same := Quotient.exact equal
  change (rotation G plain loopless point).phi.SameCycle d (G.edge d) at same
  rw [phi_eq_face] at same
  exact bridgeless d same

/-- An actual face orbit has exactly the reference face's prescribed arity. -/
theorem faceOrbit_card (d : D) :
    ((rotation G plain loopless point).faceOrbit d).card = G.arity d := by
  have same : (Finset.univ.filter fun e : D => G.face.SameCycle d e) =
      (orbitList G.face d).toFinset := by
    ext e
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, List.mem_toFinset, mem_orbitList]
  change (Finset.univ.filter fun e : D =>
    (rotation G plain loopless point).phi.SameCycle d e).card = G.arity d
  rw [phi_eq_face, same, List.toFinset_card_of_nodup (nodup_orbitList G.face d),
    length_orbitList]
  rfl

/-- This supplies all physical sphere-class fields from reference geometry.
Neither reference reducibility nor the complete Four Colour theorem is used. -/
theorem mapClass (planar : G.Planar) (connected : G.Connected) (cubic : G.Cubic)
    (bridgeless : G.Bridgeless) :
    BridgelessSphericalCubicMapData (rotation G plain loopless point) where
  spherical := ⟨ReferenceRotationRealization.cubic G plain loopless point cubic,
    euler G plain loopless point planar connected⟩
  primalConnected := primal_connected G plain loopless point connected
  vertexRotationCyclic := vertex_rotation_cyclic G plain loopless point
  edgeBridgeFree := DualTruncateMapGeometry.edgeBridgeFree_of_facesTwoSided _
    (faces_two_sided G plain loopless point bridgeless)

omit plain loopless in
/-- Every pointed reference minimal counterexample is an actual bridgeless
spherical cubic map on the identical darts. -/
theorem minimal_mapClass (minimal : G.MinimalCounterExample) :
    BridgelessSphericalCubicMapData
      (rotation G minimal.plain (minimal_loopless G minimal) point) :=
  mapClass G minimal.plain (minimal_loopless G minimal) point
    minimal.planar minimal.connected minimal.cubic minimal.bridgeless

omit plain loopless in
/-- A hypothetical reference counterexample remains a genuine counterexample
after realization; no colouring information is lost in the interpretation. -/
theorem minimal_not_tait (minimal : G.MinimalCounterExample) :
    ¬ RotationSystemTaitColorable
      (rotation G minimal.plain (minimal_loopless G minimal) point) := by
  rintro ⟨c, proper⟩
  obtain ⟨k, hk, _⟩ := SourceConstruction.reference_colouring_of_tait
    (minimal_mapClass G point minimal) c proper
  apply minimal.noncolorable
  exact ⟨k, (sourceMap_eq G _ _ point) ▸ hk⟩

section Smaller
variable {W E : Type} [Fintype W] [DecidableEq W] [Fintype E] [DecidableEq E]
  (small : RotationSystem.{0,0,0} W E)

/-- The physical induction class gives exactly the reference's admissibility
predicate, including plainness and the bound on node periods. -/
theorem sourceMap_admitted (h : BridgelessSphericalCubicMapData small) :
    (SourceConstruction.sourceMap small).PlanarBridgelessPlainPrecubic := by
  have rotate : small.rho ^ 3 = 1 := by
    ext d
    exact SourceConstruction.rho_three h.spherical.cubic h.vertexRotationCyclic d
  have nodePow : (SourceConstruction.sourceMap small).node ^ 3 = 1 := by
    change (small.rho⁻¹) ^ 3 = 1
    rw [inv_pow, rotate, inv_one]
  refine ⟨⟨⟨SourceConstruction.sourceMap_planar h, SourceConstruction.sourceMap_bridgeless h⟩,
    ⟨small.alpha_involutive, small.alpha_fixfree⟩⟩, ?_⟩
  intro d
  apply Function.IsPeriodicPt.minimalPeriod_le (by decide : 0 < 3)
  change ((SourceConstruction.sourceMap small).node ^ 3) d = d
  rw [nodePow]
  rfl

omit plain loopless in
/-- Reference minimality colours every strictly smaller physical cubic map.
The result is an actual edge-colouring witness on the candidate's carrier. -/
theorem minimal_smaller_tait (minimal : G.MinimalCounterExample) (point : D)
    (h : BridgelessSphericalCubicMapData small)
    (strict : Fintype.card W < Fintype.card (Orbit G.node)) :
    RotationSystemTaitColorable small := by
  have descent := strict_dart_descent G minimal point small h.spherical.cubic strict
  obtain ⟨k, hk⟩ := minimal.minimal (SourceConstruction.sourceMap small)
    (sourceMap_admitted small h) descent
  exact ⟨SourceConstruction.taitColoring h.spherical.cubic h.vertexRotationCyclic hk,
    SourceConstruction.taitColoring_nonzero h.spherical.cubic h.vertexRotationCyclic hk⟩

end Smaller

end
end FourColor.ReferenceRotationRealization
