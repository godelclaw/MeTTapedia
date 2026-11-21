import MettapediaFourColor.SourceCollapsedRegionAccount

/-! An original flat boundary of at least thirty forces native core degree at least eighteen. -/
namespace FourColor.FlatSourceBoundaryBudget

open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open GoertzelV24FaceDualConnectedness GoertzelV24RotationCutDartDecomposition EulerianSphere

noncomputable section
attribute [local instance] Classical.propDecidable
attribute [-instance]
  GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype
set_option backward.isDefEq.respectTransparency false

variable {X V E : Type} [Fintype X] [DecidableEq X]
  [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  {G : SimpleGraph X} [DecidableRel G.Adj] (rotation : Data G)
  (sphere : SphericalSixStarSupply.Sphere G rotation)
  (degrees : ∀ v, G.degree v = 5 ∨ G.degree v = 6)
  (R : RotationSystem.{0, 0, 0} V E) (core : V) (geometry : Geometry R)
  (simple : NativeSimpleCore.Simple R) (q : X → V) (onto : Function.Surjective q)
  (observed : G.map q = rotationPrimalGraph R)
  (single : SourceConnectedFibres.SingleCore q core)
  (flat : ∀ v, q v = core → G.degree v = 6)

include sphere degrees geometry simple onto observed single flat in
theorem lower (wide : 30 ≤ Fintype.card
    (BoundaryDart rotation.toRotationSystem (fun v => q v = core))) : 18 ≤ degree R core := by
  have empty : (SourceCollapsedRegionAccount.pentagons (G := G) q core).card = 0 := by
    apply Finset.card_eq_zero.mpr
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro v member
    simp only [SourceCollapsedRegionAccount.pentagons,Finset.mem_filter,Finset.mem_univ,
      true_and] at member
    have six := flat v member.1
    omega
  have account := SourceCollapsedRegionAccount.account rotation sphere R core geometry simple
    q onto observed single degrees
  have retained := SourceCollapsedRegionAccount.core_degrees rotation degrees q core
  rw [empty,add_zero] at account retained
  have split := Fintype.card_congr
    (retainedDartEquivInternalSumBoundary rotation.toRotationSystem (fun v => q v = core))
  have internal := GraphShoreIncidenceCount.internal_card rotation {v | q v = core}
  simp only [← Nat.card_eq_fintype_card] at split internal wide
  rw [Nat.card_sum] at split
  change Nat.card (InternalDart rotation.toRotationSystem (fun v => q v = core)) =
    2 * Nat.card (G.induce {v | q v = core}).edgeSet at internal
  rw [internal] at split
  omega

end
end FourColor.FlatSourceBoundaryBudget
