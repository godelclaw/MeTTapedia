import MettapediaFourColor.NativeSingleEarSourceReturn

/-!
# Original-source return leaves only saturated native patterns

The geometric single-ear return is consumed by a strict source induction
interface. Together with the native strict induction interface, it removes
the remaining single-ear core-six/seven cases. Every unresolved pattern now
saturates the twelve-odd budget and has core degree twice its ear count plus
six. Neither strict induction interface is discharged by this frontier.
-/
namespace FourColor.NativeSourceReturnFrontier

open SimpleGraph Mettapedia.GraphTheory.FourColor
open GoertzelV24FaceDualConnectedness EulerianSphere NativeThreeFringeSupply

noncomputable section
attribute [local instance] Classical.propDecidable
attribute [local instance] GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
attribute [-instance] GoertzelV24SeamFaceArcPartition.hitPointFintype
set_option backward.isDefEq.respectTransparency false

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  (R : RotationSystem.{0, 0, 0} V E)

/-- The source hypothesis is restricted by actual dart descent and by
independent spherical five/six geometry, not by successful reductions. -/
def SourceSmaller : Prop := ∀ {W : Type} [Fintype W] [DecidableEq W]
    (G : SimpleGraph W) [DecidableRel G.Adj] (rotation : SimpleGraphDartRotation.Data G),
    SphericalSixStarSupply.Sphere G rotation →
    (∀ v, G.degree v = 5 ∨ G.degree v = 6) →
    Nat.card G.Dart < Nat.card R.D → G.Colorable 4

variable (core : V)

theorem single_closed (geometry : Geometry R)
    (degrees : ∀ v, v ≠ core → degree R v = 3 ∨ degree R v = 5 ∨ degree R v = 6)
    (remote : ∀ v, v ≠ core → ¬ (rotationPrimalGraph R).Adj core v → 5 ≤ degree R v)
    (isolated : ∀ v, v ≠ core → degree R v = 3 → ∀ w, w ≠ core →
      (rotationPrimalGraph R).Adj v w → degree R w = 6)
    (one : (threes R core).card = 1)
    (coreDegree : degree R core = 6 ∨ degree R core = 7)
    (smaller : NativeTwoSeamContinuation.Smaller R) (sources : SourceSmaller R) :
    (rotationPrimalGraph R).Colorable 4 := by
  rcases NativeSingleEarSourceReturn.supplied R core geometry degrees remote isolated one
      coreDegree smaller with solved | pending
  · exact solved
  obtain ⟨d,three,simple,sphere,profile,strict,reconstruct⟩ := pending
  let S := NativeThreeStar.reduced R d geometry three
  have colour : (rotationPrimalGraph S).Colorable 4 :=
    sources (rotationPrimalGraph S) (NativeSimpleRealization.data S simple) sphere profile strict
  obtain ⟨whole,_⟩ := reconstruct colour.some
  exact ⟨whole⟩

structure Residual extends toSingleFrontier : NativeSingleEarFrontier.Residual R core where
  single_core_eight : (threes R core).card = 1 → degree R core = 8

theorem supplied (geometry : Geometry R) (minimum : ∀ v, 3 ≤ degree R v)
    (upper : ∀ v, v ≠ core → degree R v ≤ 6)
    (remote : ∀ v, v ≠ core → ¬ (rotationPrimalGraph R).Adj core v → 5 ≤ degree R v)
    (odd : (NativeCoreParity.oddOutside R core).card ≤ 12)
    (low : ∃ v, (rotationPrimalGraph R).Adj core v ∧ degree R v ≤ 4)
    (away : NativeSimpleCore.Away R core)
    (smaller : NativeTwoSeamContinuation.Smaller R) (sources : SourceSmaller R) :
    (rotationPrimalGraph R).Colorable 4 ∨ Residual R core := by
  rcases NativeSingleEarFrontier.supplied R core geometry minimum upper remote odd low away
      smaller with solved | remaining
  · exact Or.inl solved
  by_cases candidate : (threes R core).card = 1 ∧ degree R core ≤ 7
  · obtain ⟨one,small⟩ := candidate
    have lower := remaining.single_core_degree one
    have coreDegree : degree R core = 6 ∨ degree R core = 7 := by omega
    exact Or.inl (single_closed R core geometry remaining.degrees remote remaining.isolated
      one coreDegree smaller sources)
  · refine Or.inr ⟨remaining,?_⟩
    intro one
    have balance := NativeThreeFringeSupply.curvature_balance R core geometry remaining.degrees
    by_contra different
    exact candidate ⟨one,by omega⟩

theorem remaining_cases (geometry : Geometry R)
    (odd : (NativeCoreParity.oddOutside R core).card ≤ 12)
    (remaining : Residual R core) :
    1 ≤ (threes R core).card ∧ (threes R core).card ≤ 6 ∧
      (NativeCoreParity.oddOutside R core).card = 12 ∧
      degree R core = 2 * (threes R core).card + 6 := by
  rcases NativeSingleEarFrontier.remaining_cases R core geometry odd
      remaining.toSingleFrontier with tight | single | multiple
  · obtain ⟨six,full,coreDegree⟩ := tight
    exact ⟨by omega,by omega,full,by omega⟩
  · obtain ⟨one,_,_,balance⟩ := single
    have eight := remaining.single_core_eight one
    exact ⟨by omega,by omega,by omega,by omega⟩
  · obtain ⟨two,five,full,coreDegree⟩ := multiple
    exact ⟨by omega,by omega,full,coreDegree⟩

end
end FourColor.NativeSourceReturnFrontier
