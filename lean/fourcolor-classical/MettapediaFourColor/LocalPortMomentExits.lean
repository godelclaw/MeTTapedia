import MettapediaFourColor.LocalPortMomentNative

/-!
# Both exits have strictly more openings

Write the six masses in order as T,T,U,V,W,Z. The two fives touch,
hence have the same T on every incident edge. The triangle gives
U + Z = 3T, and the diameter identities give T − V = U − Z = W − T.
Consequently 2U = 2T + W and 2Z = 2T + V. Positivity supplies a
strict increase in either direction. A third consecutive five would
force the new mass back to T.
-/
namespace FourColor.Augment.Local.Port.Dual.Moment.Native
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open GoertzelV24FaceOrbitIncidence GoertzelV24TwoEdgeCutMinimality
open MinimalExceptionalEmbedding (graph rotation)
open FourColor.Augment.Local.Port.Wheel.Native ExceptionalCoreOrientation

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
attribute [local instance] Classical.propDecidable
attribute [-instance]
  GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype

local instance gainNeighbours {W : Type*} [Finite W] (H : SimpleGraph W) (v : W) :
    Fintype (H.neighborSet v) := Fintype.ofFinite _

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  (D : Data G) (sm : GraphBackedVertexMinimalTaitCounterexample D)
  {k : ℕ} [NeZero k] {z : Fin k → Face D} {x y h : Face D}

open GoertzelV24OrbitFaceCyclicOrder GoertzelV24BridgelessFaceTwoSided
open GoertzelV24TwoDefectParity
open PhysicalKempeBoundary (palette)
local instance gainFaces : Fintype (OrbitFace D.toRotationSystem) := Fintype.ofFinite _
local instance gainEq : DecidableEq (OrbitFace D.toRotationSystem) := Classical.typeDecidableEq _

variable {r : Fin 6 → Face D} (row : RimAt (rotation D sm) h r)
  (a : (graph D sm).degree (r 0) = 5) (b : (graph D sm).degree (r 1) = 5)

local notation "M" => mass (graph D sm) h

include row a b

theorem doubles :
    M (r 1) = M (r 0) ∧ M (r 0) = mass (graph D sm) (r 0) (r 1) ∧
    2 * M (r 2) = 2 * M (r 0) + M (r 4) ∧
    2 * M (r 5) = 2 * M (r 0) + M (r 3) := by
  have tri := (geometry D sm).triangular
  have edge : (graph D sm).Adj (r 0) (r 1) := row.edge tri 0
  have l := (symmetry _ _ _).trans (constant D sm a (row.spoke 0).symm edge)
  have t := (symmetry _ _ _).trans (constant D sm b (row.spoke 1).symm edge.symm)
  rw [symmetry _ (r 1) (r 0)] at t
  have base := flanks D sm row a b
  have hex := six D sm row
  have other : M (r 2) - M (r 5) = M (r 4) - M (r 1) := six D sm (row.add 2)
  exact ⟨t.trans l.symm,l,by omega,by omega⟩

theorem increase :
    M (r 0) < M (r 2) ∧ M (r 1) < M (r 5) := by
  obtain ⟨s,_,u,v⟩ := doubles D sm row a b
  have c := pos D sm (row.spoke 4)
  have d := pos D sm (row.spoke 3)
  constructor <;> omega

theorem no_third :
    6 ≤ (graph D sm).degree (r 2) ∧ 6 ≤ (graph D sm).degree (r 5) := by
  have tri := (geometry D sm).triangular
  have turn := increase D sm row a b
  have same := (doubles D sm row a b).1
  constructor
  · have m : 5 ≤ (graph D sm).degree (r 2) := (geometry D sm).minimum_degree (r 2)
    by_contra! less
    have e : (graph D sm).Adj (r 1) (r 2) := row.edge tri 1
    have s := constant D sm b (row.spoke 1).symm e
    have t := constant D sm (x := h) (h := r 2) (by omega) (row.spoke 2).symm e.symm
    rw [symmetry _ _ h] at s
    rw [symmetry _ _ h,symmetry _ _ (r 1)] at t
    omega
  have m : 5 ≤ (graph D sm).degree (r 5) := (geometry D sm).minimum_degree (r 5)
  by_contra! less
  have e : (graph D sm).Adj (r 0) (r 5) := (row.edge tri 5).symm
  have s := constant D sm a (row.spoke 0).symm e
  have t := constant D sm (x := h) (h := r 5) (by omega) (row.spoke 5).symm e.symm
  rw [symmetry _ _ h] at s
  rw [symmetry _ _ h,symmetry _ _ (r 0)] at t
  omega

end
end FourColor.Augment.Local.Port.Dual.Moment.Native
