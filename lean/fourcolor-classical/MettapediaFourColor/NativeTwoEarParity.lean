import MettapediaFourColor.NativeTwoEarDeletion
import MettapediaFourColor.NativeThreeStarOddBudget
import MettapediaFourColor.NativePaidThreeReduction

/-!
# Shared connector parity pays for joint deletion

The first ear can cost one odd slot. Its six-valent shared neighbour
becomes five-valent, so the second deletion is paid and recovers that
slot. The complete joint operation never increases the total odd budget.
-/
namespace FourColor.NativeTwoEarDeletion

open SimpleGraph Mettapedia.GraphTheory.FourColor
open GoertzelV24FaceDualConnectedness EulerianSphere NativeThreeStar

noncomputable section
attribute [local instance] Classical.propDecidable
attribute [local instance] GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
attribute [-instance] GoertzelV24SeamFaceArcPartition.hitPointFintype
set_option backward.isDefEq.respectTransparency false

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  (R : RotationSystem V E) (a b : R.D) (geometry : Geometry R)
  (firstThree : degree R (R.vertOf a) = 3)
  (secondThree : degree R (R.vertOf b) = 3)
  (different : R.vertOf a ≠ R.vertOf b)
  (common : R.vertOf (R.alpha b) = R.vertOf (R.alpha a))
  (apart : ¬ (rotationPrimalGraph R).Adj (R.vertOf a) (R.vertOf b))

local notation "S" => NativeThreeStar.reduced R a geometry firstThree
local notation "c" => R.vertOf (R.alpha a)
local notation "C" => NativeThreeStar.project R a geometry firstThree c
local notation "T" => reduced R a b geometry firstThree secondThree different common apart
local notation "K" => core R a b geometry firstThree secondThree different common apart

theorem odd_budget (x : V) (six : degree R x = 6)
    (firstEdge : (rotationPrimalGraph R).Adj (R.vertOf a) x)
    (secondEdge : (rotationPrimalGraph R).Adj (R.vertOf b) x)
    (coreEdge : (rotationPrimalGraph R).Adj c x) :
    (NativeCoreParity.oddOutside T K).card ≤ (NativeCoreParity.oddOutside R c).card := by
  let d := secondDart R a b geometry firstThree different common
  let g := sphere_reduced R a geometry firstThree
  let three := second_degree R a b geometry firstThree secondThree different common apart
  let X := NativeThreeStar.project R a geometry firstThree x
  have firstAway : x ≠ R.vertOf a := by intro same; rw [same,firstThree] at six; omega
  have valueX : X.val = x := project_value R a geometry firstThree x firstAway
  have firstBalance := degree_loss R a geometry firstThree X
  rw [valueX,ite_eq_left firstEdge,six] at firstBalance
  have firstDegree : degree S X = 5 := by omega
  have atCore : NativeThreeStar.neighbour S d 0 = C :=
    second_core R a b geometry firstThree different common
  have Xaway : X ≠ C := by
    intro same
    have value := congrArg Subtype.val same
    rw [valueX,first_core] at value
    exact coreEdge.ne value.symm
  have secondAdjacent : (rotationPrimalGraph S).Adj ((S).vertOf d) X := by
    apply (induced_adjacency R a geometry firstThree _ _).mpr
    change (rotationPrimalGraph R).Adj (R.vertOf b) X.val
    rwa [valueX]
  obtain ⟨e,source,target⟩ := secondAdjacent
  obtain ⟨i,same⟩ := NativeThreeStar.hub_dart S d g three e source
  have value : NativeThreeStar.neighbour S d i = X :=
    (congrArg (fun e => (S).vertOf ((S).alpha e)) same).trans target
  have notZero : i ≠ 0 := by
    intro zero
    rw [zero,atCore] at value
    exact Xaway value.symm
  have odd : Odd (degree S (NativeThreeStar.neighbour S d i)) := by
    rw [value,firstDegree]
    decide
  have paid := NativePaidThreeReduction.paid_budget S d g three ⟨i,notZero,odd⟩
  rw [atCore] at paid
  change (NativeCoreParity.oddOutside T K).card + 1 ≤
    (NativeCoreParity.oddOutside S C).card at paid
  have unpaid := NativeThreeStarOddBudget.unpaid_budget R a geometry firstThree
  change (NativeCoreParity.oddOutside S C).card ≤
    (NativeCoreParity.oddOutside R c).card + 1 at unpaid
  omega

end
end FourColor.NativeTwoEarDeletion
