import MettapediaFourColor.SourceRetainedWheelInterior
import MettapediaFourColor.SourceTightRegionComponent

/-!
# The original hub and petals belong to one strict interior component

All their complete stars lie in the enlarged source region. Actual hub
edges connect the seven distinct vertices without meeting its frontier.
-/
namespace FourColor.SourceWheelInteriorComponent

open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open GoertzelV24FaceDualConnectedness

noncomputable section
attribute [local instance] Classical.propDecidable
attribute [-instance]
  GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype
set_option backward.isDefEq.respectTransparency false

variable {X V E : Type} [Fintype X] [DecidableEq X]
  [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  {G : SimpleGraph X} [DecidableRel G.Adj]
  (rotation : Data G) (sphere : SphericalSixStarSupply.Sphere G rotation)
  (R : RotationSystem.{0, 0, 0} V E) (core : V) (q : X → V)
  (P : MatchedWheelOccurrence.Data G)
  (retained : ∀ x ∈ P.cluster, q x = core)
  (freeWithin : ∀ i, SourceEarCoreBoundary.region R core q (P.free i))

local notation "side" => SourceEarCoreBoundary.region R core q
local notation "I" => SourceRegionFrontier.interior rotation side

include sphere retained in
theorem hub_interior : I P.hub := by
  apply SourceRetainedWheelInterior.interior_of_star R core q rotation sphere P.hub
    (Or.inl (retained _ P.hub_mem_cluster))
  intro y edge
  obtain ⟨i,rfl⟩ := (P.hub_adj y).mp edge
  exact Or.inl (retained _ (P.petal_mem_cluster i))

include sphere retained freeWithin in
theorem petal_interior (i : Fin (P.n + 2)) : I (P.petal i) := by
  apply SourceRetainedWheelInterior.interior_of_star R core q rotation sphere (P.petal i)
    (Or.inl (retained _ (P.petal_mem_cluster i)))
  intro y edge
  rcases P.neighbor_mem_support i edge with member | ⟨j,same⟩
  · exact Or.inl (retained _ member)
  · rw [← same]
    exact freeWithin j

include sphere retained freeWithin in
theorem component_count (six : P.n + 2 = 6) :
    7 ≤ Nat.card {x // SourceTightRegionComponent.component G I P.hub
      (hub_interior rotation sphere R core q P retained) x} := by
  let h := hub_interior rotation sphere R core q P retained
  let C := SourceTightRegionComponent.component G I P.hub h
  have petals (i : Fin (P.n+2)) : C (P.petal i) := by
    have within := petal_interior rotation sphere R core q P retained freeWithin i
    exact ⟨within,(show (G.induce {x | I x}).Adj ⟨P.hub,h⟩ ⟨P.petal i,within⟩ from
      (P.hub_adj _).mpr ⟨i,rfl⟩).reachable⟩
  let embed : Option (Fin (P.n+2)) → {x // C x} := fun i =>
    match i with
    | none => ⟨P.hub,SourceTightRegionComponent.root_member G I P.hub h⟩
    | some j => ⟨P.petal j,petals j⟩
  have injective : Function.Injective embed := by
    intro i j same
    have value := congrArg (fun x : {x // C x} => x.val) same
    cases i with
    | none =>
      cases j with
      | none => rfl
      | some j => exact (P.hub_ne_petal j value).elim
    | some i =>
      cases j with
      | none => exact (P.hub_ne_petal i value.symm).elim
      | some j => exact congrArg some (P.petal_injective value)
  have count := Nat.card_le_card_of_injective embed injective
  simpa only [Nat.card_eq_fintype_card,Fintype.card_option,Fintype.card_fin,six] using count

end
end FourColor.SourceWheelInteriorComponent
