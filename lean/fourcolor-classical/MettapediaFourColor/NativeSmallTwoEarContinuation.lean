import MettapediaFourColor.NativeTightEarInterface
import MettapediaFourColor.NativeTwoEarMinimum
import MettapediaFourColor.NativeMarkerBudget

/-!
# A six-valent core with exactly two isolated ears supplies strict continuation

If the ears share a noncore connector, the joint shared-six theorem applies.
Otherwise every surviving noncore vertex still has degree at least five.
The old core becomes four-valent. Its actual neighbour supplies a new marker,
so the strict smaller map lies in the same induction domain. The complete
colouring reconstructs through both actual ear deletions.
-/
namespace FourColor.NativeSmallTwoEarContinuation

open SimpleGraph Mettapedia.GraphTheory.FourColor
open GoertzelV24FaceDualConnectedness EulerianSphere NativeThreeStar

noncomputable section
attribute [local instance] Classical.propDecidable
attribute [local instance] GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
attribute [-instance] GoertzelV24SeamFaceArcPartition.hitPointFintype
set_option backward.isDefEq.respectTransparency false

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  (R : RotationSystem.{0, 0, 0} V E) (a b : R.D) (geometry : Geometry R)
  (firstThree : degree R (R.vertOf a) = 3)
  (secondThree : degree R (R.vertOf b) = 3)
  (different : R.vertOf a ≠ R.vertOf b)
  (common : R.vertOf (R.alpha b) = R.vertOf (R.alpha a))
  (apart : ¬ (rotationPrimalGraph R).Adj (R.vertOf a) (R.vertOf b))

local notation "S" => NativeThreeStar.reduced R a geometry firstThree
local notation "c" => R.vertOf (R.alpha a)
local notation "T" => NativeTwoEarDeletion.reduced R a b geometry
  firstThree secondThree different common apart
local notation "K" => NativeTwoEarDeletion.core R a b geometry
  firstThree secondThree different common apart

include geometry firstThree secondThree different common apart in
theorem core_value : (K).val.val = c := by
  let d := NativeTwoEarDeletion.secondDart R a b geometry firstThree different common
  let g := NativeThreeStar.sphere_reduced R a geometry firstThree
  let three := NativeTwoEarDeletion.second_degree R a b geometry firstThree secondThree
    different common apart
  let C := NativeThreeStar.project R a geometry firstThree c
  have away : C ≠ (S).vertOf d := by
    intro same
    have value := congrArg Subtype.val same
    change C.val = R.vertOf b at value
    rw [NativeTwoEarDeletion.first_core] at value
    exact R.no_self_loops b (common.trans value).symm
  have value : (K).val = C := NativeThreeStar.project_value S d g three C away
  exact (congrArg Subtype.val value).trans
    (NativeTwoEarDeletion.first_core R a geometry firstThree)

include geometry firstThree secondThree different common apart in
theorem odd_budget : (NativeCoreParity.oddOutside T K).card ≤
    (NativeCoreParity.oddOutside R c).card + 2 := by
  let d := NativeTwoEarDeletion.secondDart R a b geometry firstThree different common
  let g := NativeThreeStar.sphere_reduced R a geometry firstThree
  let three := NativeTwoEarDeletion.second_degree R a b geometry firstThree secondThree
    different common apart
  have first := NativeThreeStarOddBudget.unpaid_budget R a geometry firstThree
  change (NativeCoreParity.oddOutside S (NativeThreeStar.project R a geometry firstThree c)).card ≤
    (NativeCoreParity.oddOutside R c).card + 1 at first
  have second := NativeThreeStarOddBudget.unpaid_budget S d g three
  rw [NativeTwoEarDeletion.second_core] at second
  change (NativeCoreParity.oddOutside T K).card ≤
    (NativeCoreParity.oddOutside S (NativeThreeStar.project R a geometry firstThree c)).card + 1
      at second
  omega

include geometry firstThree secondThree different common apart in
theorem separated_colourable
    (upper : ∀ v, v ≠ c → degree R v ≤ 6)
    (rest : ∀ v, v ≠ c → v ≠ R.vertOf a → v ≠ R.vertOf b → 5 ≤ degree R v)
    (six : degree R c = 6)
    (isolated : ∀ u, u = R.vertOf a ∨ u = R.vertOf b → ∀ v, v ≠ c →
      (rotationPrimalGraph R).Adj u v → degree R v = 6)
    (noShared : ∀ v, v ≠ c → ¬ ((rotationPrimalGraph R).Adj (R.vertOf a) v ∧
      (rotationPrimalGraph R).Adj (R.vertOf b) v))
    (budget : (NativeCoreParity.oddOutside R c).card ≤ 9)
    (smaller : NativeTwoSeamContinuation.Smaller R) : (rotationPrimalGraph R).Colorable 4 := by
  have sphere := NativeTwoEarDeletion.sphere R a b geometry firstThree secondThree
    different common apart
  have value := core_value R a b geometry firstThree secondThree different common apart
  have coreDegree : degree T K = 4 := by
    have balance := NativeTwoEarDeletion.degree_balance R a b geometry firstThree secondThree
      different common apart K
    have nearA : (rotationPrimalGraph R).Adj (R.vertOf a) c := ⟨a,rfl,rfl⟩
    have nearB : (rotationPrimalGraph R).Adj (R.vertOf b) c := ⟨b,rfl,common⟩
    rw [value,ite_eq_left nearA,ite_eq_left nearB,six] at balance
    omega
  have high : ∀ v, v ≠ K → 5 ≤ degree T v := by
    intro v away
    have originalAway : v.val.val ≠ c := fun same => away (Subtype.ext (Subtype.ext
      (same.trans value.symm)))
    have notA := (NativeThreeStar.retained_vertex_iff R a geometry firstThree v.val.val).mp
      v.val.property
    have notB := (NativeThreeStar.retained_vertex_iff S
      (NativeTwoEarDeletion.secondDart R a b geometry firstThree different common)
      (NativeThreeStar.sphere_reduced R a geometry firstThree)
      (NativeTwoEarDeletion.second_degree R a b geometry firstThree secondThree
        different common apart) v.val).mp v.property
    have notB' : v.val.val ≠ R.vertOf b := fun same => notB (Subtype.ext same)
    have old := rest _ originalAway notA notB'
    have balance := NativeTwoEarDeletion.degree_balance R a b geometry firstThree secondThree
      different common apart v
    have separate := noShared _ originalAway
    by_cases first : (rotationPrimalGraph R).Adj (R.vertOf a) v.val.val
    · have even := isolated _ (Or.inl rfl) _ originalAway first
      have second : ¬ (rotationPrimalGraph R).Adj (R.vertOf b) v.val.val :=
        fun edge => separate ⟨first,edge⟩
      rw [ite_eq_left first,ite_eq_right second,even] at balance
      omega
    · by_cases second : (rotationPrimalGraph R).Adj (R.vertOf b) v.val.val
      · have even := isolated _ (Or.inr rfl) _ originalAway second
        rw [ite_eq_right first,ite_eq_left second,even] at balance
        omega
      · rw [ite_eq_right first,ite_eq_right second] at balance
        omega
  have higher : ∀ v, degree T v ≤ 6 := by
    intro v
    by_cases same : v = K
    · rw [same,coreDegree]; decide
    · have originalAway : v.val.val ≠ c := fun equal => same (Subtype.ext (Subtype.ext
        (equal.trans value.symm)))
      have bound := upper _ originalAway
      have balance := NativeTwoEarDeletion.degree_balance R a b geometry firstThree secondThree
        different common apart v
      omega
  have count := odd_budget R a b geometry firstThree secondThree different common apart
  obtain ⟨next,higher',remote',budget',low⟩ := NativeMarkerBudget.unique_low_frame T K sphere
    (le_of_eq coreDegree) high higher (by omega)
  have minimum' : ∀ v, 3 ≤ degree T v := by
    intro v
    by_cases same : v = K
    · rw [same,coreDegree]; decide
    · exact (by decide : 3 ≤ 5).trans (high v same)
  have drop := NativeTwoEarDeletion.dart_count R a b geometry firstThree secondThree
    different common apart
  have strict : Nat.card (T).D < Nat.card R.D := by
    simp only [Nat.card_eq_fintype_card]
    omega
  have colour := smaller T next sphere minimum' higher' remote' budget' low strict
  obtain ⟨full,_⟩ := NativeTwoEarDeletion.reconstruct R a b geometry firstThree secondThree
    different common apart colour.some
  exact ⟨full⟩

end
end FourColor.NativeSmallTwoEarContinuation
