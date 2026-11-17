import MettapediaFourColor.NativeHighCoreContinuation
import MettapediaFourColor.NativeThreeStarOddBudget

/-!
# A spare odd slot funds an actual three-star continuation

Three-deletion costs at most one odd slot. A different low core neighbour
survives with its actual edge and supplies the next low fringe. Terminating
two-star cleanup returns a strictly smaller minimum-three native map with
complete shared reconstruction. Coexisting degree-three and degree-four
noncore vertices supply this operation whenever at least one odd slot is
unused; no legal opposite pair or paid neighbour is assumed.
-/
namespace FourColor.NativeReserveThreeContinuation

open SimpleGraph Mettapedia.GraphTheory.FourColor
open GoertzelV24FaceDualConnectedness EulerianSphere NativeThreeStar
open NativeTwoNormalization

noncomputable section
attribute [local instance] Classical.propDecidable
attribute [local instance] GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
attribute [-instance] GoertzelV24SeamFaceArcPartition.hitPointFintype
set_option backward.isDefEq.respectTransparency false

universe u v w
variable {V : Type u} {E : Type v}
  [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  (R : RotationSystem.{u, v, w} V E)

section Star
variable (d : R.D) (geometry : Geometry R) (three : degree R (R.vertOf d) = 3)
local notation "S" => NativeThreeStar.reduced R d geometry three
local notation "c" => neighbour R d 0
local notation "C" => project R d geometry three c

include geometry three

theorem low_survives (x : V) (edge : (rotationPrimalGraph R).Adj c x)
    (away : x ≠ R.vertOf d) (low : degree R x ≤ 4) :
    ∃ y, (rotationPrimalGraph S).Adj C y ∧ degree S y ≤ 4 := by
  let y := project R d geometry three x
  have value : y.val = x := project_value R d geometry three x away
  have balance := degree_loss R d geometry three y
  rw [value] at balance
  have bound : degree S y ≤ 4 := by
    change degree S y +
      (if (rotationPrimalGraph R).Adj (R.vertOf d) x then 1 else 0) = degree R x at balance
    omega
  refine ⟨y,?_,bound⟩
  apply (induced_adjacency R d geometry three C y).mpr
  rw [NativeCoreThreeStar.core_value,value]
  exact edge

theorem normalized
    (upper : ∀ x, x ≠ c → degree R x ≤ 6)
    (remote : ∀ x, x ≠ c → ¬ (rotationPrimalGraph R).Adj c x → 5 ≤ degree R x)
    (reserve : (NativeCoreParity.oddOutside R c).card ≤ 11)
    (otherLow : ∃ x, (rotationPrimalGraph R).Adj c x ∧ x ≠ R.vertOf d ∧ degree R x ≤ 4) :
    (rotationPrimalGraph R).Colorable 4 ∨ ∃ F : Form R, 0 < F.steps := by
  have sphere := NativeThreeStar.sphere_reduced R d geometry three
  have higher := NativeCoreThreeStar.upper R d geometry three upper
  have lower := NativeCoreThreeStar.remote_minimum R d geometry three remote
  have cost := NativeThreeStarOddBudget.unpaid_budget R d geometry three
  have budget : (NativeCoreParity.oddOutside S C).card ≤ 12 := by
    have bound := cost.trans (Nat.add_le_add_right reserve 1)
    exact bound
  obtain ⟨x,edge,away,low⟩ := otherLow
  have nextLow := low_survives R d geometry three x edge away low
  rcases NativeTwoNormalization.normalize S C sphere higher lower budget nextLow with
    solved | normalized
  · obtain ⟨full,_⟩ := NativeThreeStar.reconstruct R d geometry three solved.some
    exact Or.inl ⟨full⟩
  · obtain ⟨next⟩ := normalized
    exact Or.inr ⟨NativeHighCoreContinuation.prepend_three R d geometry three next,
      by simp [NativeHighCoreContinuation.prepend_three]⟩

end Star

theorem supplied (core : V) (geometry : Geometry R)
    (upper : ∀ x, x ≠ core → degree R x ≤ 6)
    (remote : ∀ x, x ≠ core → ¬ (rotationPrimalGraph R).Adj core x → 5 ≤ degree R x)
    (reserve : (NativeCoreParity.oddOutside R core).card ≤ 11)
    (hasThree : ∃ x, x ≠ core ∧ degree R x = 3)
    (hasFour : ∃ x, x ≠ core ∧ degree R x = 4) :
    (rotationPrimalGraph R).Colorable 4 ∨ ∃ F : Form R, 0 < F.steps := by
  obtain ⟨x,away,three⟩ := hasThree
  obtain ⟨y,different,four⟩ := hasFour
  have edge (v : V) (notCore : v ≠ core) (low : degree R v ≤ 4) :
      (rotationPrimalGraph R).Adj core v := by
    by_contra absent
    have higher := remote v notCore absent
    omega
  obtain ⟨e,source,target⟩ := edge x away (by omega)
  let d := R.alpha e
  have nativeThree : degree R (R.vertOf d) = 3 := by rw [target]; exact three
  have atCore : neighbour R d 0 = core := by
    change R.vertOf (R.alpha (R.alpha e)) = core
    simpa only [R.alpha_involutive] using source
  have upper' : ∀ v, v ≠ neighbour R d 0 → degree R v ≤ 6 := by
    simpa only [atCore] using upper
  have remote' : ∀ v, v ≠ neighbour R d 0 →
      ¬ (rotationPrimalGraph R).Adj (neighbour R d 0) v → 5 ≤ degree R v := by
    simpa only [atCore] using remote
  have reserve' : (NativeCoreParity.oddOutside R (neighbour R d 0)).card ≤ 11 := by
    simpa only [atCore] using reserve
  apply normalized R d geometry nativeThree upper' remote' reserve'
  refine ⟨y,?_,?_,le_of_eq four⟩
  · rw [atCore]
    exact edge y different (le_of_eq four)
  · intro same
    have equal := congrArg (degree R) (same.trans target)
    omega

end
end FourColor.NativeReserveThreeContinuation
