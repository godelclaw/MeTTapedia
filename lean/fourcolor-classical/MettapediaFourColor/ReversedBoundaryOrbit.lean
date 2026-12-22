import MettapediaFourColor.ReversedBoundaryLocal

/-!
# Propagation around one complete actual boundary orbit

A single entered dart and the two supplied port cases propagate around
all of the original face orbit. Membership refers to one fixed complete
new boundary, retaining the original endpoints and reversed directions.
-/
namespace FourColor.ReversedBoundaryOrbit

open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open GoertzelV24RotationCutDartDecomposition L0NativeMinimumPerimeter InducedShoreRotation
open GoertzelV24FaceOrbitIncidence GoertzelV24FaceDualConnectedness GoertzelV24OrbitFaceWalk
open InducedRotationStep BoundaryRotationCorners ReversedBoundaryLocal

noncomputable section
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false
attribute [-instance]
  GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype

variable {V : Type} [Fintype V] [DecidableEq V]
  {G : SimpleGraph V} [DecidableRel G.Adj] (data : Data G) (side : Set V)
  (sphere : GoertzelV24TwoEdgeCutMinimality.BridgelessSphericalCubicMapData data.toRotationSystem)
  (old : BoundaryCycle data side)
  (noIsolated : ∀ v ∈ side, ∃ w ∈ side, G.Adj v w)
  (uniqueOld : Function.Injective
    (fun p : BoundaryDart data.toRotationSystem (· ∈ side) => p.val.val.fst))

local notation "R" => data.toRotationSystem
local notation "J" => exteriorSide data side old

include sphere noIsolated uniqueOld in
theorem all (new : BoundaryCycle data J)
    (uniqueNew : Function.Injective
      (fun p : BoundaryDart data.toRotationSystem (· ∈ J) => p.val.val.fst))
    (supply : ∀ (d : (G.induce side).Dart), d ∈ old.walk.darts →
      (∀ p : BoundaryDart R (· ∈ side), p.val.val.fst ≠ d.fst.val) →
        ∃ p : BoundaryDart R (· ∈ J), p.val.val.fst = d.fst.val)
    (seed : ∃ (d : (G.induce side).Dart),
      d ∈ old.walk.darts ∧ OnBoundary data J new (ambient side d).symm) :
    ∀ (d : (G.induce side).Dart), d ∈ old.walk.darts →
      OnBoundary data J new (ambient side d).symm := by
  obtain ⟨first,onOld,entered⟩ := seed
  intro d member
  let phi := (inducedData data side old.outer).toRotationSystem.phi
  have boundaryDarts := old.darts
  have shoreType :
      GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
        (fun v : V => v ∈ side) = (inferInstance : Fintype side) := Subsingleton.elim _ _
  rw [shoreType] at boundaryDarts
  have firstFace := (mem_faceOrbitDarts_iff (inducedData data side old.outer)
    old.root first).mp (boundaryDarts ▸ onOld)
  have lastFace := (mem_faceOrbitDarts_iff (inducedData data side old.outer)
    old.root d).mp (boundaryDarts ▸ member)
  have same : phi.SameCycle first d := Quotient.exact (firstFace.trans lastFace.symm)
  obtain ⟨n,reaches⟩ := same.inv.exists_nat_pow_eq
  have inductionStep : ∀ n : ℕ,
      (phi⁻¹ ^ n) first ∈ old.walk.darts ∧
      OnBoundary data J new (ambient side ((phi⁻¹ ^ n) first)).symm := by
    intro n
    induction n with
    | zero => simpa only [pow_zero,Equiv.Perm.one_apply] using And.intro onOld entered
    | succ n ih =>
      have memberNext := predecessor_mem data side old ((phi⁻¹ ^ n) first) ih.1
      have enteredNext := propagate data side sphere old noIsolated uniqueOld new uniqueNew
        supply ((phi⁻¹ ^ n) first) ih.1 ih.2
      have joint := And.intro memberNext enteredNext
      change phi⁻¹ ((phi⁻¹ ^ n) first) ∈ old.walk.darts ∧
        OnBoundary data J new (ambient side (phi⁻¹ ((phi⁻¹ ^ n) first))).symm at joint
      simpa only [pow_succ',Equiv.Perm.mul_apply] using joint
  exact reaches ▸ (inductionStep n).2

end
end FourColor.ReversedBoundaryOrbit
