import MettapediaFourColor.EulerianFourStarCore
import MettapediaFourColor.EulerianFourStarLabels

/-!
# Spherical geometry supplies a legal opposite pair

If both pairs of opposite neighbours are blocked by equality or adjacency,
their actual spokes and connecting edges form an alternating ribbon core.
The last edge of that core would create a handle. Euler equality excludes
this, including when one or both pairs of opposite neighbours coincide.
-/

namespace FourColor.EulerianFourStarSupply

open Equiv Equiv.Perm
open Mettapedia.GraphTheory.FourColor
open EulerianSphere EulerianDartGeometry EulerianFourStar EulerianFourStarCore
open FourSpokeObstruction EmbeddedPermutationCore
open GoertzelV24MapEulerBound GoertzelV24WordReachability
open GoertzelV24FaceDualConnectedness
open PlanarMapBoundaryRestriction MapEulerDefect

noncomputable section
attribute [local instance] Classical.propDecidable

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  (R : RotationSystem V E) (d : R.D) (geometry : Geometry R)
  (four : degree R (R.vertOf d) = 4) (minimum : ∀ v, 4 ≤ degree R v)

include geometry four minimum

theorem no_blocked_core (b c : Bool) (a f : R.D)
    (zero : Connection R d b 0 2 a) (one : Connection R d c 1 3 f) : False := by
  let e := embedding R d geometry four minimum b c a f zero one
  let pair := (e (base b c 3),e (base b c 7))
  let rest := mapEdges e (restIndex b c)
  have planar : PlaneEdges R.rho (pair :: rest) :=
    embedded_planar R d geometry four minimum b c a f zero one
  have distinct : ∀ p ∈ pair :: rest, p.1 ≠ p.2 := by
    intro p member
    change p ∈ mapEdges e (edgesIndex b c) at member
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp member
    exact fun eq => edgesIndex_distinct b c q hq (e.injective eq)
  have order : returnCode R.rho e = turnIndex b c :=
    embedding_rotation R d geometry four minimum b c a f zero one
  have connected : WordReachable (R.rho :: swapGenerators rest) pair.1 pair.2 :=
    reachable_image R.rho e (turnIndex b c) order (restIndex b c) (rest_connected b c)
  have same := (plane_tail_and_split R.rho pair rest distinct planar).2 connected
  have freshLeft : swapProduct rest pair.1 = pair.1 := by
    exact (product_image e (restIndex b c) (base b c 3)).trans
      (congrArg e (restIndex_fresh b c).1)
  have freshRight : swapProduct rest pair.2 = pair.2 := by
    exact (product_image e (restIndex b c) (base b c 7)).trans
      (congrArg e (restIndex_fresh b c).2)
  have same' := (same_face_iff_of_fresh R.rho pair rest freshLeft freshRight).mp same
  exact separated_facesIndex b c
    ((faces_iff R.rho e (turnIndex b c) order (restIndex b c) (base b c 3) (base b c 7)).mp same')

omit geometry four minimum in
theorem connection_of_blocked (i j : Fin 4)
    (blocked : neighbour R d i = neighbour R d j ∨
      (rotationPrimalGraph R).Adj (neighbour R d i) (neighbour R d j)) :
    ∃ b a, Connection R d b i j a := by
  rcases blocked with same | adjacent
  · exact ⟨false,R.outer,same⟩
  · obtain ⟨a,source,target⟩ := adjacent
    exact ⟨true,a,source,target⟩

/-- One opposite pair is distinct and nonadjacent. Its existence comes
from actual sphere geometry, with no successful-colouring hypothesis. -/
theorem legal_pair :
    (neighbour R d 0 ≠ neighbour R d 2 ∧
      ¬ (rotationPrimalGraph R).Adj (neighbour R d 0) (neighbour R d 2)) ∨
    (neighbour R d 1 ≠ neighbour R d 3 ∧
      ¬ (rotationPrimalGraph R).Adj (neighbour R d 1) (neighbour R d 3)) := by
  by_contra absent
  have first : neighbour R d 0 = neighbour R d 2 ∨
      (rotationPrimalGraph R).Adj (neighbour R d 0) (neighbour R d 2) := by tauto
  have second : neighbour R d 1 = neighbour R d 3 ∨
      (rotationPrimalGraph R).Adj (neighbour R d 1) (neighbour R d 3) := by tauto
  obtain ⟨b,a,hzero⟩ := connection_of_blocked R d 0 2 first
  obtain ⟨c,f,hone⟩ := connection_of_blocked R d 1 3 second
  exact no_blocked_core R d geometry four minimum b c a f hzero hone

/-- Rebase the cyclic star at most once, so the supplied pair has the
orientation consumed by the native folding operation. -/
theorem supplied_fold : ∃ x : R.D,
    R.vertOf x = R.vertOf d ∧ degree R (R.vertOf x) = 4 ∧ LegalPair R x := by
  rcases legal_pair R d geometry four minimum with first | second
  · exact ⟨d,rfl,four,first.1,first.2⟩
  · have zero : neighbour R (R.rho d) 0 = neighbour R d 1 := by
      simp [neighbour,reverse,spoke,pow_succ]
    have two : neighbour R (R.rho d) 2 = neighbour R d 3 := by
      simp [neighbour,reverse,spoke,pow_succ]
    refine ⟨R.rho d,R.vert_rho d,?_,?_⟩
    · rw [R.vert_rho]
      exact four
    · constructor
      · rw [zero,two]
        exact second.1
      · rw [zero,two]
        exact second.2

end
end FourColor.EulerianFourStarSupply
