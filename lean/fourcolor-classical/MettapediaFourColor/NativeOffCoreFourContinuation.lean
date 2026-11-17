import MettapediaFourColor.NativeOffCoreFourBudget
import MettapediaFourColor.NativeTwoSeamContinuation

/-!
# A blocked core pair supplies a guarded off-core continuation

Spherical geometry supplies the other legal pair. Its degree-sum guard
keeps the merged vertex within the noncore bound; the original blocking
edge supplies the next low neighbour. Native two-star cleanup either
colours the map independently or returns a strictly smaller minimum-three
problem in the same domain. The fold is not assigned deletion ancestry.
-/
namespace FourColor.NativeOffCoreFourContinuation

open SimpleGraph Mettapedia.GraphTheory.FourColor
open GoertzelV24FaceDualConnectedness EulerianSphere EulerianFourStar

noncomputable section
attribute [local instance] Classical.propDecidable
attribute [local instance] GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
attribute [-instance] GoertzelV24SeamFaceArcPartition.hitPointFintype
set_option backward.isDefEq.respectTransparency false

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  (R : RotationSystem.{0, 0, 0} V E) (d : R.D) (geometry : Geometry R)
  (four : degree R (R.vertOf d) = 4) (minimum : ∀ v, 3 ≤ degree R v)

include geometry four minimum in
theorem supplied_legal
    (blocked : (rotationPrimalGraph R).Adj (neighbour R d 1) (neighbour R d 3)) :
    LegalPair R d := by
  rcases EulerianFourStarSupply.legal_pair R d geometry four minimum with first | second
  · exact ⟨first.1,first.2⟩
  · exact (second.2 blocked).elim

variable (blocked : (rotationPrimalGraph R).Adj (neighbour R d 1) (neighbour R d 3))
local notation "L" => supplied_legal R d geometry four minimum blocked
local notation "S" => reduced R d geometry four minimum L
local notation "q" => vertexLabel R d L
local notation "c" => neighbour R d 1
local notation "C" => q c

theorem normalized
    (upper : ∀ v, v ≠ c → degree R v ≤ 6)
    (remote : ∀ v, v ≠ c → ¬ (rotationPrimalGraph R).Adj c v → 5 ≤ degree R v)
    (odd : (NativeCoreParity.oddOutside R c).card ≤ 12)
    (sum : degree R (neighbour R d 0) + degree R (neighbour R d 2) ≤ 10) :
    (rotationPrimalGraph R).Colorable 4 ∨
      ∃ F : NativeTwoNormalization.Form S, Nat.card F.map.D < Nat.card R.D := by
  have sphere := sphere_reduced R d geometry four minimum L
  have higher := NativeOffCoreFourDegree.upper R d geometry four minimum L upper sum
  have lower := NativeOffCoreFourBudget.remote_minimum R d geometry four minimum L blocked remote
  have budget := (NativeOffCoreFourBudget.odd_budget R d geometry four minimum L).trans odd
  have low := NativeOffCoreFourDegree.supplied_low R d geometry four minimum L upper blocked
  rcases NativeTwoNormalization.normalize S C sphere higher lower budget low with
    solved | normalized
  · obtain ⟨full,_⟩ := FourFoldFourColouring.reconstruct R d geometry four minimum L solved.some
    exact Or.inl ⟨full⟩
  · obtain ⟨F⟩ := normalized
    have size : Nat.card F.map.D ≤ Nat.card (S).D := by
      simpa only [Nat.card_eq_fintype_card] using NativeTwoNormalization.size_le S F
    have strict : Nat.card (S).D < Nat.card R.D := by
      simpa only [Nat.card_eq_fintype_card] using
        reduced_strict_darts R d geometry four minimum L
    exact Or.inr ⟨F,size.trans_lt strict⟩

theorem reconstruct (F : NativeTwoNormalization.Form S)
    (colour : (rotationPrimalGraph F.map).Coloring (Fin 4)) :
    ∃ full : (rotationPrimalGraph R).Coloring (Fin 4),
      ∀ v, v ≠ R.vertOf d → ∀ w, F.vertexMap w = q v → full v = colour w := by
  obtain ⟨middle,restoreRest⟩ := F.reconstruct colour
  obtain ⟨full,restoreFirst⟩ := FourFoldFourColouring.reconstruct R d geometry four minimum L middle
  refine ⟨full,?_⟩
  intro v away w same
  rw [restoreFirst v away,← same,restoreRest]

include geometry four minimum blocked in
theorem colourable_of_smaller
    (upper : ∀ v, v ≠ c → degree R v ≤ 6)
    (remote : ∀ v, v ≠ c → ¬ (rotationPrimalGraph R).Adj c v → 5 ≤ degree R v)
    (odd : (NativeCoreParity.oddOutside R c).card ≤ 12)
    (sum : degree R (neighbour R d 0) + degree R (neighbour R d 2) ≤ 10)
    (smaller : NativeTwoSeamContinuation.Smaller R) : (rotationPrimalGraph R).Colorable 4 := by
  rcases normalized R d geometry four minimum blocked upper remote odd sum with solved | next
  · exact solved
  · obtain ⟨F,strict⟩ := next
    have colour := smaller F.map F.core F.geometry F.minimum F.upper F.remote F.odd F.low strict
    obtain ⟨full,_⟩ := reconstruct R d geometry four minimum blocked F colour.some
    exact ⟨full⟩

omit blocked in
include geometry four in
theorem original_orientation
    (edge : (rotationPrimalGraph R).Adj (neighbour R d 0) (neighbour R d 2))
    (sum : degree R (neighbour R d 1) + degree R (neighbour R d 3) ≤ 10) :
    ∃ x : R.D, R.vertOf x = R.vertOf d ∧ neighbour R x 1 = neighbour R d 0 ∧
      (rotationPrimalGraph R).Adj (neighbour R x 1) (neighbour R x 3) ∧
      degree R (neighbour R x 0) + degree R (neighbour R x 2) ≤ 10 := by
  let x := R.rho (R.rho (R.rho d))
  have turn := period R d geometry four
  have zero : neighbour R x 0 = neighbour R d 3 := by
    simp [x,neighbour,reverse,spoke,pow_succ]
  have one : neighbour R x 1 = neighbour R d 0 := by
    simp [x,neighbour,reverse,spoke,pow_succ,turn]
  have two : neighbour R x 2 = neighbour R d 1 := by
    simp [x,neighbour,reverse,spoke,pow_succ,turn]
  have three : neighbour R x 3 = neighbour R d 2 := by
    simp [x,neighbour,reverse,spoke,pow_succ,turn]
  refine ⟨x,by simp [x,R.vert_rho],one,?_,?_⟩
  · rw [one,three]
    exact edge
  · rw [zero,two,Nat.add_comm]
    exact sum

omit blocked in
include geometry four minimum in
theorem original_blocked_colourable
    (edge : (rotationPrimalGraph R).Adj (neighbour R d 0) (neighbour R d 2))
    (upper : ∀ v, v ≠ neighbour R d 0 → degree R v ≤ 6)
    (remote : ∀ v, v ≠ neighbour R d 0 →
      ¬ (rotationPrimalGraph R).Adj (neighbour R d 0) v → 5 ≤ degree R v)
    (odd : (NativeCoreParity.oddOutside R (neighbour R d 0)).card ≤ 12)
    (sum : degree R (neighbour R d 1) + degree R (neighbour R d 3) ≤ 10)
    (smaller : NativeTwoSeamContinuation.Smaller R) : (rotationPrimalGraph R).Colorable 4 := by
  obtain ⟨x,source,core,blocked,sum⟩ := original_orientation R d geometry four edge sum
  have four' : degree R (R.vertOf x) = 4 := by rw [source]; exact four
  apply colourable_of_smaller R x geometry four' minimum blocked
  · simpa only [core] using upper
  · simpa only [core] using remote
  · simpa only [core] using odd
  · exact sum
  · exact smaller

end
end FourColor.NativeOffCoreFourContinuation
