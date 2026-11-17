import MettapediaFourColor.NativeCoreThreeStar

/-!
# Joint native deletion of two nonadjacent three-valent ears

Both operations use first returns on the surviving original darts.
The complete smaller colouring is restored through both ears in reverse
order. A common six-valent neighbour becomes four-valent, so the joint
operation supplies a low fringe even when neither single deletion does.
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

def secondDart : (S).D := ⟨b,different.symm,common ▸ (R.no_self_loops a).symm⟩

include secondThree apart in
theorem second_degree : degree S ((S).vertOf
    (secondDart R a b geometry firstThree different common)) = 3 := by
  have balance := degree_loss R a geometry firstThree
    ((S).vertOf (secondDart R a b geometry firstThree different common))
  change degree S ((S).vertOf (secondDart R a b geometry firstThree different common)) +
    (if (rotationPrimalGraph R).Adj (R.vertOf a) (R.vertOf b) then 1 else 0) =
      degree R (R.vertOf b) at balance
  rw [ite_eq_right apart,Nat.add_zero,secondThree] at balance
  exact balance

def reduced := NativeThreeStar.reduced S
  (secondDart R a b geometry firstThree different common)
  (sphere_reduced R a geometry firstThree)
  (second_degree R a b geometry firstThree secondThree different common apart)

local notation "T" => reduced R a b geometry firstThree secondThree different common apart

def core := NativeThreeStar.project S
  (secondDart R a b geometry firstThree different common)
  (sphere_reduced R a geometry firstThree)
  (second_degree R a b geometry firstThree secondThree different common apart) C

theorem first_core : (C).val = c :=
  project_value R a geometry firstThree c (R.no_self_loops a).symm

theorem second_core : NativeThreeStar.neighbour S
    (secondDart R a b geometry firstThree different common) 0 = C := by
  apply Subtype.ext
  change R.vertOf (R.alpha b) = (C).val
  rw [first_core]
  exact common

theorem sphere : Geometry T := NativeThreeStar.sphere_reduced S
  (secondDart R a b geometry firstThree different common)
  (sphere_reduced R a geometry firstThree)
  (second_degree R a b geometry firstThree secondThree different common apart)

theorem dart_count : Fintype.card (T).D + 12 = Fintype.card R.D := by
  have first := NativeThreeStar.dart_count R a geometry firstThree
  have second := NativeThreeStar.dart_count S
    (secondDart R a b geometry firstThree different common)
    (sphere_reduced R a geometry firstThree)
    (second_degree R a b geometry firstThree secondThree different common apart)
  change Fintype.card (T).D + 6 = Fintype.card (S).D at second
  omega

theorem reconstruct (colour : (rotationPrimalGraph T).Coloring (Fin 4)) :
    ∃ full : (rotationPrimalGraph R).Coloring (Fin 4),
      ∀ v, full v.val.val = colour v := by
  obtain ⟨middle,restoreSecond⟩ := NativeThreeStar.reconstruct S
    (secondDart R a b geometry firstThree different common)
    (sphere_reduced R a geometry firstThree)
    (second_degree R a b geometry firstThree secondThree different common apart) colour
  obtain ⟨full,restoreFirst⟩ := NativeThreeStar.reconstruct R a geometry firstThree middle
  exact ⟨full,fun v => (restoreFirst v.val).trans (restoreSecond v)⟩

theorem preserves
    (upper : ∀ v, v ≠ c → degree R v ≤ 6)
    (remote : ∀ v, v ≠ c → ¬ (rotationPrimalGraph R).Adj c v → 5 ≤ degree R v)
    (budget : (NativeCoreCurvature.remoteFive R c).card ≤ 12) :
    let K := core R a b geometry firstThree secondThree different common apart
    (∀ v, v ≠ K → degree T v ≤ 6) ∧
    (∀ v, v ≠ K → ¬ (rotationPrimalGraph T).Adj K v → 5 ≤ degree T v) ∧
    (NativeCoreCurvature.remoteFive T K).card ≤ 12 := by
  let d := secondDart R a b geometry firstThree different common
  let g := sphere_reduced R a geometry firstThree
  let three := second_degree R a b geometry firstThree secondThree different common apart
  have atCore : NativeThreeStar.neighbour S d 0 = C :=
    second_core R a b geometry firstThree different common
  have firstUpper := NativeCoreThreeStar.upper R a geometry firstThree upper
  have firstRemote := NativeCoreThreeStar.remote_minimum R a geometry firstThree remote
  have firstBudget := (NativeCoreThreeStar.remote_fives R a geometry firstThree).trans budget
  have secondUpper := NativeCoreThreeStar.upper S d g three
  have secondRemote := NativeCoreThreeStar.remote_minimum S d g three
  have secondBudget := NativeCoreThreeStar.remote_fives S d g three
  rw [atCore] at secondUpper secondRemote secondBudget
  exact ⟨secondUpper firstUpper,secondRemote firstRemote,secondBudget.trans firstBudget⟩

theorem supplied_connector (x : V) (six : degree R x = 6)
    (firstEdge : (rotationPrimalGraph R).Adj (R.vertOf a) x)
    (secondEdge : (rotationPrimalGraph R).Adj (R.vertOf b) x)
    (coreEdge : (rotationPrimalGraph R).Adj c x) :
    ∃ v, (rotationPrimalGraph T).Adj
      (core R a b geometry firstThree secondThree different common apart) v ∧
      degree T v = 4 := by
  let d := secondDart R a b geometry firstThree different common
  let g := sphere_reduced R a geometry firstThree
  let three := second_degree R a b geometry firstThree secondThree different common apart
  let X := NativeThreeStar.project R a geometry firstThree x
  let Y := NativeThreeStar.project S d g three X
  have firstAway : x ≠ R.vertOf a := by intro same; rw [same,firstThree] at six; omega
  have secondAway : x ≠ R.vertOf b := by intro same; rw [same,secondThree] at six; omega
  have valueX : X.val = x := project_value R a geometry firstThree x firstAway
  have retainedSecond : X ≠ (S).vertOf d := by
    intro same
    have value := congrArg Subtype.val same
    change X.val = R.vertOf b at value
    exact secondAway (valueX.symm.trans value)
  have valueY : Y.val = X := project_value S d g three X retainedSecond
  have firstDegree := degree_loss R a geometry firstThree X
  rw [valueX,ite_eq_left firstEdge,six] at firstDegree
  have secondAdjacent : (rotationPrimalGraph S).Adj ((S).vertOf d) X := by
    apply (induced_adjacency R a geometry firstThree _ _).mpr
    change (rotationPrimalGraph R).Adj (R.vertOf b) X.val
    rwa [valueX]
  have secondDegree := degree_loss S d g three Y
  rw [valueY,ite_eq_left secondAdjacent] at secondDegree
  change degree T Y + 1 = degree S X at secondDegree
  have coreAway : C ≠ (S).vertOf d := by
    intro same
    have value := congrArg Subtype.val same
    change (C).val = R.vertOf b at value
    rw [first_core] at value
    exact R.no_self_loops b (common.trans value).symm
  have coreValue : (core R a b geometry firstThree secondThree different common apart).val = C :=
    project_value S d g three C coreAway
  refine ⟨Y,?_,by omega⟩
  apply (induced_adjacency S d g three _ _).mpr
  rw [coreValue,valueY]
  apply (induced_adjacency R a geometry firstThree _ _).mpr
  rw [first_core,valueX]
  exact coreEdge

end
end FourColor.NativeTwoEarDeletion
