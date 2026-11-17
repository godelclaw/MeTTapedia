import MettapediaFourColor.NativeTwelveOddSupply
import MettapediaFourColor.NativeTwoEarMinimum

/-!
# Actual high-core reductions selected by the twelve-odd budget

The selected branches use literal native deletions, not a favourable
colouring choice. They retain spherical geometry, remote degree bounds,
the odd resource, a new low fringe and one complete reconstruction field.
A core of degree at most eighteen is an unresolved alternative, not a
terminal colouring result. Blocked four-folds remain separate.
-/
namespace FourColor.NativeTwelveOddReduction

open SimpleGraph Mettapedia.GraphTheory.FourColor
open GoertzelV24FaceDualConnectedness EulerianSphere NativeThreeStar

noncomputable section
attribute [local instance] Classical.propDecidable
attribute [local instance] GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
attribute [-instance] GoertzelV24SeamFaceArcPartition.hitPointFintype
set_option backward.isDefEq.respectTransparency false

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  (R : RotationSystem V E) (core : V) (geometry : Geometry R)

def Paid : Prop :=
  ∃ d : R.D, ∃ three : degree R (R.vertOf d) = 3,
    neighbour R d 0 = core ∧
    let S := NativeThreeStar.reduced R d geometry three
    let C := NativeThreeStar.project R d geometry three core
    Geometry S ∧ Fintype.card S.D + 6 = Fintype.card R.D ∧
      (∀ v, 2 ≤ degree S v) ∧
      (∀ v, v ≠ C → degree S v ≤ 6) ∧
      (∀ v, v ≠ C → ¬ (rotationPrimalGraph S).Adj C v → 5 ≤ degree S v) ∧
      (NativeCoreCurvature.remoteFive S C).card ≤ 12 ∧
      (NativeCoreParity.oddOutside S C).card + 1 ≤
        (NativeCoreParity.oddOutside R core).card ∧
      (NativeCoreParity.oddOutside S C).card ≤ 11 ∧
      (∃ v, (rotationPrimalGraph S).Adj C v ∧ degree S v ≤ 4) ∧
      (∀ colour : (rotationPrimalGraph S).Coloring (Fin 4),
        ∃ full : (rotationPrimalGraph R).Coloring (Fin 4),
          ∀ v, full v.val = colour v)

def Joint : Prop :=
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
      (∀ v, 3 ≤ degree T v) ∧
      (∀ v, v ≠ K → degree T v ≤ 6) ∧
      (∀ v, v ≠ K → ¬ (rotationPrimalGraph T).Adj K v → 5 ≤ degree T v) ∧
      (NativeCoreCurvature.remoteFive T K).card ≤ 12 ∧
      (NativeCoreParity.oddOutside T K).card ≤
        (NativeCoreParity.oddOutside R core).card ∧
      (NativeCoreParity.oddOutside T K).card ≤ 12 ∧
      (∃ v, (rotationPrimalGraph T).Adj K v ∧ degree T v = 4) ∧
      (∀ colour : (rotationPrimalGraph T).Coloring (Fin 4),
        ∃ full : (rotationPrimalGraph R).Coloring (Fin 4),
          ∀ v, full v.val.val = colour v)

theorem remote_budget (odd : (NativeCoreParity.oddOutside R core).card ≤ 12) :
    (NativeCoreCurvature.remoteFive R core).card ≤ 12 := by
  apply (Finset.card_le_card _).trans odd
  intro v member
  obtain ⟨away,_,five⟩ := (Finset.mem_filter.mp member).2
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,away,by rw [five]; decide⟩

theorem paid (minimum : ∀ v, 3 ≤ degree R v)
    (upper : ∀ v, v ≠ core → degree R v ≤ 6)
    (remote : ∀ v, v ≠ core → ¬ (rotationPrimalGraph R).Adj core v → 5 ≤ degree R v)
    (odd : (NativeCoreParity.oddOutside R core).card ≤ 12)
    (ear : NativeTwelveOddSupply.PaidEar R core) : Paid R core geometry := by
  obtain ⟨d,three,atCore,neighbourOdd⟩ := ear
  have upper' : ∀ v, v ≠ neighbour R d 0 → degree R v ≤ 6 := by
    simpa only [atCore] using upper
  have remote' : ∀ v, v ≠ neighbour R d 0 →
      ¬ (rotationPrimalGraph R).Adj (neighbour R d 0) v → 5 ≤ degree R v := by
    simpa only [atCore] using remote
  have budget' : (NativeCoreCurvature.remoteFive R (neighbour R d 0)).card ≤ 12 := by
    simpa only [atCore] using remote_budget R core odd
  have result := NativePaidThreeReduction.reduction R d geometry three
    upper' remote' budget' neighbourOdd
  rw [atCore] at result
  obtain ⟨sphere,strict,higher,lower,fives,budget,low,reconstruct⟩ := result
  refine ⟨d,three,atCore,?_⟩
  dsimp only
  exact ⟨sphere,strict,NativeCoreThreeStar.minimum_two R d geometry three minimum,
    higher,lower,fives,budget,by omega,low,reconstruct⟩

theorem joint (minimum : ∀ v, 3 ≤ degree R v)
    (upper : ∀ v, v ≠ core → degree R v ≤ 6)
    (noFour : ∀ v, v ≠ core → degree R v ≠ 4)
    (remote : ∀ v, v ≠ core → ¬ (rotationPrimalGraph R).Adj core v → 5 ≤ degree R v)
    (odd : (NativeCoreParity.oddOutside R core).card ≤ 12)
    (high : 19 ≤ degree R core)
    (isolated : ∀ v, v ≠ core → degree R v = 3 → ∀ w, w ≠ core →
      (rotationPrimalGraph R).Adj v w → degree R w = 6) : Joint R core geometry := by
  have profile := NativeTwelveOddSupply.degrees R core minimum upper noFour
  have pressure := NativeTwelveOddSupply.high_core_pressure R core geometry profile odd high
  obtain ⟨a,b,first,second,different,common,apart,atCore,
    sphere,strict,higher,lower,fives,budget,low,reconstruct⟩ :=
    NativeJointEarReduction.supplied R core geometry minimum profile remote
      (remote_budget R core odd) isolated pressure
  have firstAway : R.vertOf a ≠ core := by
    rw [← atCore]
    exact R.no_self_loops a
  have secondAway : R.vertOf b ≠ core := by
    rw [← atCore,← common]
    exact R.no_self_loops b
  have safe : ∀ v, v ≠ R.vertOf (R.alpha a) →
      ((rotationPrimalGraph R).Adj (R.vertOf a) v ∨
        (rotationPrimalGraph R).Adj (R.vertOf b) v) → 5 ≤ degree R v := by
    intro v away edge
    rw [atCore] at away
    rcases edge with firstEdge | secondEdge
    · rw [isolated _ firstAway first _ away firstEdge]; decide
    · rw [isolated _ secondAway second _ away secondEdge]; decide
  have nextMinimum := NativeTwoEarDeletion.minimum_three R a b geometry first second
    different common apart minimum (by rw [atCore]; omega) safe
  refine ⟨a,b,first,second,different,common,apart,atCore,?_⟩
  dsimp only
  exact ⟨sphere,strict,nextMinimum,higher,lower,fives,budget,budget.trans odd,low,reconstruct⟩

theorem supplied (minimum : ∀ v, 3 ≤ degree R v)
    (upper : ∀ v, v ≠ core → degree R v ≤ 6)
    (noFour : ∀ v, v ≠ core → degree R v ≠ 4)
    (remote : ∀ v, v ≠ core → ¬ (rotationPrimalGraph R).Adj core v → 5 ≤ degree R v)
    (odd : (NativeCoreParity.oddOutside R core).card ≤ 12)
    (high : 19 ≤ degree R core) : Paid R core geometry ∨ Joint R core geometry := by
  have profile := NativeTwelveOddSupply.degrees R core minimum upper noFour
  rcases NativeTwelveOddSupply.paid_or_isolated R core geometry profile remote with ear | isolated
  · exact Or.inl (paid R core geometry minimum upper remote odd ear)
  · exact Or.inr (joint R core geometry minimum upper noFour remote odd high isolated)

theorem low_core_or_reduction (minimum : ∀ v, 3 ≤ degree R v)
    (upper : ∀ v, v ≠ core → degree R v ≤ 6)
    (noFour : ∀ v, v ≠ core → degree R v ≠ 4)
    (remote : ∀ v, v ≠ core → ¬ (rotationPrimalGraph R).Adj core v → 5 ≤ degree R v)
    (odd : (NativeCoreParity.oddOutside R core).card ≤ 12) :
    degree R core ≤ 18 ∨ Paid R core geometry ∨ Joint R core geometry := by
  by_cases small : degree R core ≤ 18
  · exact Or.inl small
  · exact Or.inr (supplied R core geometry minimum upper noFour remote odd (by omega))

end
end FourColor.NativeTwelveOddReduction
