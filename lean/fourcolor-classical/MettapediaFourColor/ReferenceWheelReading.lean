import MettapediaFourColor.ReferenceEvenWheelExclusion
import MettapediaFourColor.LocalPreembedding

/-!
# Exact reference observations on the native wheel

The same primal and facial-dual dart equivalences used for strict descent
also preserve edge reversal and carry reference face traversal to the
native vertex rotation. Complete native degrees and ordered petals can
therefore be read directly from reference arities.
-/

namespace FourColor.ReferenceWheelReading

open Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open GoertzelV24RotationSystemPrimalGraphBacking GoertzelV24MinimalFaceIntersections
open ReferenceRotationRealization ReferenceEvenWheelExclusion

noncomputable section
attribute [local instance] Classical.propDecidable
local instance (A : Type*) : DecidableEq A := Classical.typeDecidableEq A
set_option backward.isDefEq.respectTransparency false

attribute [-instance]
  GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype

local instance {W : Type*} [Finite W] (H : SimpleGraph W) (v : W) :
    Fintype (H.neighborSet v) := Fintype.ofFinite _

variable {D : Type} [Fintype D] [DecidableEq D]
  (G : Hypermap D) (minimal : G.MinimalCounterExample) (point : D)

abbrev primal : D ≃
    (GoertzelV24FaceDualConnectedness.rotationPrimalGraph (minimalRotation G minimal point)).Dart :=
  primalDartEquiv (minimalRotation G minimal point) (minimal_simple G minimal point)
abbrev dual := ActualDualRotation.darts (original G minimal point).toRotationSystem
  (native G minimal point).facesTwoSided
  (pairwiseUniqueSharedInteriorEdges (original G minimal point) (native G minimal point))
abbrev darts : D ≃ (dualGraph G minimal point).Dart :=
  (primal G minimal point).trans (dual G minimal point)
abbrev rotation := MinimalExceptionalEmbedding.rotation
  (original G minimal point) (native G minimal point)

theorem flip (x : D) : darts G minimal point (G.edge x) = (darts G minimal point x).symm := by
  have first := primalDartEquiv_alpha (minimalRotation G minimal point)
    (minimal_simple G minimal point) x
  change primal G minimal point (G.edge x) = (primal G minimal point x).symm at first
  change dual G minimal point (primal G minimal point (G.edge x)) = _
  rw [first]
  exact primalDartEquiv_alpha
    (ActualDualRotation.dual (original G minimal point).toRotationSystem
      (native G minimal point).facesTwoSided)
    (ActualDualRotation.dual_endpoints_injective _ _
      (pairwiseUniqueSharedInteriorEdges (original G minimal point) (native G minimal point))) _

theorem step (x : D) : (rotation G minimal point).vertexRotation (darts G minimal point x) =
    darts G minimal point (G.face x) := by
  have first : (original G minimal point).toRotationSystem.phi (primal G minimal point x) =
      primal G minimal point (G.face x) := by
    have reading : (original G minimal point).toRotationSystem.phi (primal G minimal point x) =
        primal G minimal point ((minimalRotation G minimal point).phi x) :=
      (primalDartEquiv_phi (minimalRotation G minimal point)
        (minimal_simple G minimal point) x).symm
    exact reading.trans (congrArg (primal G minimal point)
      (congrArg (fun p : Equiv.Perm D => p x)
        (phi_eq_face G minimal.plain (minimal_loopless G minimal) point)))
  have second := ActualDualRotation.data_step (original G minimal point).toRotationSystem
    (native G minimal point).facesTwoSided
    (pairwiseUniqueSharedInteriorEdges (original G minimal point) (native G minimal point))
    (primal G minimal point x)
  change (rotation G minimal point).vertexRotation (darts G minimal point x) =
    dual G minimal point ((original G minimal point).toRotationSystem.phi
      (primal G minimal point x)) at second
  exact second.trans (congrArg (dual G minimal point) first)

/-- All three permutations agree on the exact original dart equivalence. -/
theorem map_eq : DualGraphQuery.map (rotation G minimal point) =
    G.relabel (darts G minimal point) := by
  let A := DualGraphQuery.map (rotation G minimal point)
  let B := G.relabel (darts G minimal point)
  have edge : A.edge = B.edge := by
    apply Equiv.ext
    intro y
    obtain ⟨x, rfl⟩ := (darts G minimal point).surjective y
    change (darts G minimal point x).symm =
      (G.relabel (darts G minimal point)).edge (darts G minimal point x)
    rw [Hypermap.relabel_edge]
    exact (flip G minimal point x).symm
  have face : A.face = B.face := by
    apply Equiv.ext
    intro y
    obtain ⟨x, rfl⟩ := (darts G minimal point).surjective y
    change (rotation G minimal point).vertexRotation (darts G minimal point x) =
      (G.relabel (darts G minimal point)).face (darts G minimal point x)
    rw [Hypermap.relabel_face]
    exact step G minimal point x
  have node : A.node = B.node := by
    have same : A.node * A.face = B.node * A.face := by
      rw [A.node_mul_face_eq_edge_inv, face, B.node_mul_face_eq_edge_inv, edge]
    exact mul_right_cancel same
  exact Hypermap.ext edge node face

theorem degree (x : D) : (dualGraph G minimal point).degree (darts G minimal point x).fst =
    G.arity x := by
  have eq := DualGraphQuery.arity_eq_degree (rotation G minimal point)
    (MinimalExceptionalEmbedding.cyclic (original G minimal point) (native G minimal point))
    (darts G minimal point x)
  rw [map_eq] at eq
  exact eq.symm.trans (Hypermap.arity_relabel G (darts G minimal point) x)

theorem power (k : ℕ) (x : D) :
    ((rotation G minimal point).vertexRotation ^ k) (darts G minimal point x) =
      darts G minimal point ((G.face ^ k) x) := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [pow_succ', Equiv.Perm.mul_apply, ih, step]

theorem petal_degree {n : ℕ} (x : D) (i : EvenWheelBoundaryReading.Index n) :
    (dualGraph G minimal point).degree
      (EvenWheelIndependentHats.petal (original G minimal point) (native G minimal point)
        (darts G minimal point x) i) = G.arity (G.edge ((G.face ^ i.val) x)) := by
  change (dualGraph G minimal point).degree
    (((rotation G minimal point).vertexRotation ^ i.val) (darts G minimal point x)).snd = _
  rw [power]
  have eq := degree G minimal point (G.edge ((G.face ^ i.val) x))
  rw [flip] at eq
  exact eq

end
end FourColor.ReferenceWheelReading
