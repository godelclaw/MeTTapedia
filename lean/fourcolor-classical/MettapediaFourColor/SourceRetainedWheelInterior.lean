import MettapediaFourColor.SourceEarHingeSupply
import MettapediaFourColor.CoreWheelEntry

/-!
# A retained original wheel supplies seven strict interior vertices

Every original free attachment meets three vertices in the retained core.
A non-ear exterior vertex has only one original core neighbour, so each
free attachment must belong to the core or to its selected ears. The
complete original stars of the hub and all six petals therefore lie in
that enlarged region. Its literal mixed frontier contains none of them.
-/
namespace FourColor.SourceRetainedWheelInterior

open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open GoertzelV24FaceDualConnectedness EulerianSphere NativeThreeFringeSupply

noncomputable section
attribute [local instance] Classical.propDecidable
attribute [-instance]
  GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype
set_option backward.isDefEq.respectTransparency false

variable {X V E : Type} [Fintype X] [DecidableEq X]
  [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  {G : SimpleGraph X} [DecidableRel G.Adj]
  (originalDegrees : ∀ x, G.degree x = 5 ∨ G.degree x = 6)
  (R : RotationSystem.{0, 0, 0} V E) (core : V)
  (degrees : ∀ v, v ≠ core → degree R v = 3 ∨ degree R v = 5 ∨ degree R v = 6)
  (q : X → V) (A : OriginalLowOddAncestry.Data G R core)
  (readback : ∀ v, v ≠ core → q (A.vertex v) = v)
  (simple : NativeSimpleCore.Simple R) (observed : G.map q = rotationPrimalGraph R)
  (single : SourceConnectedFibres.SingleCore q core)
  (P : MatchedWheelOccurrence.Data G)
  (retained : ∀ x ∈ P.cluster, q x = core)
  (triples : ∀ i, ∃ a b : X, a ≠ b ∧ G.Adj (P.free i) a ∧
    G.Adj (P.free i) b ∧ q a = core ∧ q b = core)

local notation "side" => SourceEarCoreBoundary.region R core q

omit [DecidableEq X] in
include originalDegrees degrees readback simple observed single retained triples in
theorem free_within (i : Fin (P.n + 2)) : side (P.free i) := by
  by_cases atCore : q (P.free i) = core
  · exact Or.inl atCore
  by_cases atEar : q (P.free i) ∈ threes R core
  · exact Or.inr atEar
  have atLabel : A.vertex (q (P.free i)) = P.free i := by
    rcases single _ _ (readback _ atCore) with same | marked
    · exact same
    · exact (atCore ((readback _ atCore).symm.trans marked)).elim
  have edge : (rotationPrimalGraph R).Adj core (q (P.free i)) := by
    have mapped := SimpleGraph.map_adj_apply' (f := q) (P.free_adj i)
      (by rw [retained _ (P.petal_mem_cluster i)]; exact fun same => atCore same.symm)
    rwa [observed,retained _ (P.petal_mem_cluster i)] at mapped
  have member : q (P.free i) ∈ SourceEarHingeSupply.rim R core :=
    Finset.mem_sdiff.mpr ⟨((rotationPrimalGraph R).mem_neighborFinset core _).mpr edge,atEar⟩
  obtain ⟨parent,_,only⟩ := SourceEarHingeSupply.unique_parent originalDegrees R core
    degrees q A readback simple observed single _ member
  obtain ⟨a,b,different,first,last,atA,atB⟩ := triples i
  have sameA := only a ⟨atLabel.symm ▸ first,atA⟩
  have sameB := only b ⟨atLabel.symm ▸ last,atB⟩
  exact (different (sameA.trans sameB.symm)).elim

variable (rotation : Data G) (sphere : SphericalSixStarSupply.Sphere G rotation)

include sphere in
theorem interior_of_star (x : X) (inside : side x)
    (closed : ∀ y, G.Adj x y → side y) :
    SourceRegionFrontier.interior rotation side x := by
  refine ⟨inside,?_⟩
  intro member
  obtain ⟨y,outside,edge⟩ := SourceRegionFrontier.boundary_near_outside rotation sphere
    side x member
  exact outside (closed y edge)

include originalDegrees degrees readback simple observed single retained triples sphere in
theorem supplied (six : P.n + 2 = 6) :
    7 ≤ Nat.card {x // SourceRegionFrontier.interior rotation side x} := by
  have free := free_within originalDegrees R core degrees q A readback simple observed single
    P retained triples
  have hub : SourceRegionFrontier.interior rotation side P.hub := by
    apply interior_of_star R core q rotation sphere P.hub
      (Or.inl (retained _ P.hub_mem_cluster))
    intro y edge
    obtain ⟨i,rfl⟩ := (P.hub_adj y).mp edge
    exact Or.inl (retained _ (P.petal_mem_cluster i))
  have petals (i : Fin (P.n + 2)) :
      SourceRegionFrontier.interior rotation side (P.petal i) := by
    apply interior_of_star R core q rotation sphere (P.petal i)
      (Or.inl (retained _ (P.petal_mem_cluster i)))
    intro y edge
    rcases P.neighbor_mem_support i edge with inside | ⟨j,same⟩
    · exact Or.inl (retained _ inside)
    · rw [← same]
      exact free j
  let embed : Option (Fin (P.n + 2)) →
      {x // SourceRegionFrontier.interior rotation side x} := fun i =>
    match i with
    | none => ⟨P.hub,hub⟩
    | some j => ⟨P.petal j,petals j⟩
  have injective : Function.Injective embed := by
    intro i j same
    have value := congrArg (fun x : {x // SourceRegionFrontier.interior rotation side x} =>
      x.val) same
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

include originalDegrees degrees readback simple observed single sphere in
theorem geometric (domain : WheelGeometricDomain.Data rotation) (d : G.Dart)
    (six : G.degree d.fst = 6)
    (profile : ∀ i : EvenWheelBoundaryReading.Index 1,
      G.degree (EvenWheelBoundaryReading.petal rotation d i) = 6)
    (marked : ∀ x ∈ (CoreWheelEntry.occurrence rotation domain d six profile
      (by decide : Even 6)).cluster, q x = core) :
    7 ≤ Nat.card {x // SourceRegionFrontier.interior rotation side x} := by
  let wheel := CoreWheelEntry.occurrence rotation domain d six profile (by decide : Even 6)
  apply supplied originalDegrees R core degrees q A readback simple observed single wheel
    marked _ rotation sphere rfl
  intro i
  obtain ⟨a,b,c,first,last,_,different,_,_,atA,atB,_⟩ :=
    CoreWheelEntry.triple rotation domain d six profile (by decide : Even 6) i
  exact ⟨a,b,different,first,last,marked a atA,marked b atB⟩

end
end FourColor.SourceRetainedWheelInterior
