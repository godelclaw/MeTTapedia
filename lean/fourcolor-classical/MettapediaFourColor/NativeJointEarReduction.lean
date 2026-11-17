import MettapediaFourColor.NativeJointEarGeometry
import MettapediaFourColor.NativeTwoEarParity

/-!
# Geometry supplies a joint two-ear reduction

The cyclic packing supplier chooses the two actual ears. Deleting both
preserves the remote curvature frame, loses twelve darts and supplies an
actual four-valent core neighbour. Every complete smaller colouring
reconstructs the source. The total odd noncore count does not increase.
The remaining opposite fold and universal original-source selection
are separate obligations.
-/
namespace FourColor.NativeJointEarReduction

open SimpleGraph Mettapedia.GraphTheory.FourColor
open GoertzelV24FaceDualConnectedness EulerianSphere NativeJointEarSupply

noncomputable section
attribute [local instance] Classical.propDecidable
attribute [local instance] GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
attribute [-instance] GoertzelV24SeamFaceArcPartition.hitPointFintype
set_option backward.isDefEq.respectTransparency false

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  (R : RotationSystem V E) (core : V) (geometry : Geometry R)

theorem supplied
    (minimum : ∀ v, 3 ≤ degree R v)
    (degrees : ∀ v, v ≠ core → degree R v = 3 ∨ degree R v = 5 ∨ degree R v = 6)
    (remote : ∀ v, v ≠ core → ¬ (rotationPrimalGraph R).Adj core v → 5 ≤ degree R v)
    (budget : (NativeCoreCurvature.remoteFive R core).card ≤ 12)
    (isolated : ∀ v, v ≠ core → degree R v = 3 → ∀ w, w ≠ core →
      (rotationPrimalGraph R).Adj v w → degree R w = 6)
    (pressure : (NativeCoreParity.oddOutside R core).card <
      (NativeThreeFringeSupply.threes R core).card + 6) :
    ∃ a b : R.D, ∃ firstThree : degree R (R.vertOf a) = 3,
      ∃ secondThree : degree R (R.vertOf b) = 3,
      ∃ different : R.vertOf a ≠ R.vertOf b,
      ∃ common : R.vertOf (R.alpha b) = R.vertOf (R.alpha a),
      ∃ apart : ¬ (rotationPrimalGraph R).Adj (R.vertOf a) (R.vertOf b),
      R.vertOf (R.alpha a) = core ∧
      let T := NativeTwoEarDeletion.reduced R a b geometry
        firstThree secondThree different common apart
      let K := NativeTwoEarDeletion.core R a b geometry
        firstThree secondThree different common apart
      Geometry T ∧ Fintype.card T.D + 12 = Fintype.card R.D ∧
        (∀ v, v ≠ K → degree T v ≤ 6) ∧
        (∀ v, v ≠ K → ¬ (rotationPrimalGraph T).Adj K v → 5 ≤ degree T v) ∧
        (NativeCoreCurvature.remoteFive T K).card ≤ 12 ∧
        (NativeCoreParity.oddOutside T K).card ≤ (NativeCoreParity.oddOutside R core).card ∧
        (∃ v, (rotationPrimalGraph T).Adj K v ∧ degree T v = 4) ∧
        (∀ colour : (rotationPrimalGraph T).Coloring (Fin 4),
          ∃ full : (rotationPrimalGraph R).Coloring (Fin 4),
            ∀ v, full v.val.val = colour v) := by
  obtain ⟨e,source,first,last,different,six⟩ :=
    supplied_pair R core geometry minimum degrees remote isolated pressure
  let a := R.alpha e
  let b := R.alpha (R.rho (R.rho e))
  let x := target R (R.rho e)
  have firstThree : degree R (R.vertOf a) = 3 := first
  have secondThree : degree R (R.vertOf b) = 3 := last
  have earsDifferent : R.vertOf a ≠ R.vertOf b := different
  have atCore : R.vertOf (R.alpha a) = core := by
    simpa only [a,R.alpha_involutive] using source
  have common : R.vertOf (R.alpha b) = R.vertOf (R.alpha a) := by
    simp only [a,b,R.alpha_involutive,R.vert_rho]
  have firstAway : R.vertOf a ≠ core := by
    rw [← source]
    exact (R.no_self_loops e).symm
  have secondAway : R.vertOf b ≠ core := by
    have away := (R.no_self_loops (R.rho (R.rho e))).symm
    simpa only [R.vert_rho,source] using away
  have apart : ¬ (rotationPrimalGraph R).Adj (R.vertOf a) (R.vertOf b) := by
    intro edge
    have even := isolated _ firstAway firstThree _ secondAway edge
    omega
  have upper : ∀ v, v ≠ R.vertOf (R.alpha a) → degree R v ≤ 6 := by
    intro v away
    rw [atCore] at away
    rcases degrees v away with h | h | h <;> omega
  have remote' : ∀ v, v ≠ R.vertOf (R.alpha a) →
      ¬ (rotationPrimalGraph R).Adj (R.vertOf (R.alpha a)) v → 5 ≤ degree R v := by
    simpa only [atCore] using remote
  have budget' : (NativeCoreCurvature.remoteFive R (R.vertOf (R.alpha a))).card ≤ 12 := by
    simpa only [atCore] using budget
  obtain ⟨higher,lower,fives⟩ := NativeTwoEarDeletion.preserves R a b geometry
    firstThree secondThree earsDifferent common apart upper remote' budget'
  have firstEdge : (rotationPrimalGraph R).Adj (R.vertOf a) x :=
    EulerianFourStar.consecutive_neighbour_edge R geometry e
  have secondEdge : (rotationPrimalGraph R).Adj (R.vertOf b) x :=
    (EulerianFourStar.consecutive_neighbour_edge R geometry (R.rho e)).symm
  have coreEdge : (rotationPrimalGraph R).Adj (R.vertOf (R.alpha a)) x := by
    refine ⟨R.rho e,?_,rfl⟩
    simp only [a,R.alpha_involutive,R.vert_rho]
  have low := NativeTwoEarDeletion.supplied_connector R a b geometry
    firstThree secondThree earsDifferent common apart x six firstEdge secondEdge coreEdge
  have parity := NativeTwoEarDeletion.odd_budget R a b geometry
    firstThree secondThree earsDifferent common apart x six firstEdge secondEdge coreEdge
  rw [atCore] at parity
  refine ⟨a,b,firstThree,secondThree,earsDifferent,common,apart,atCore,?_⟩
  dsimp only
  exact ⟨NativeTwoEarDeletion.sphere R a b geometry firstThree secondThree
    earsDifferent common apart,
    NativeTwoEarDeletion.dart_count R a b geometry firstThree secondThree
      earsDifferent common apart,higher,lower,fives,parity,low,
    NativeTwoEarDeletion.reconstruct R a b geometry firstThree secondThree
      earsDifferent common apart⟩

end
end FourColor.NativeJointEarReduction
