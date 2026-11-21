import MettapediaFourColor.SourceRetainedWheelBalanced
import MettapediaFourColor.SourceBoundaryInteriorBudget

/-!
# Actual retained-wheel geometry supplies its strict interior account

The original quotient, wheel and saturated native stars supply connected
exterior geometry, a complete all-six hub star, a large actual component
and the interior edge budget. No colouring or successful continuation is
an input to these geometric data.
-/
namespace FourColor.SourceRetainedWheelInteriorFrame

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
  (rotation : Data G) (R : RotationSystem.{0, 0, 0} V E) (core : V) (q : X → V)

local notation "side" => SourceEarCoreBoundary.region R core q
local notation "I" => SourceRegionFrontier.interior rotation side

structure Frame (root : X) (p m : ℕ) : Prop where
  outside : (G.induce {x | ¬ I x}).Connected
  opposite : 7 ≤ Nat.card {x // ¬ I x}
  lower : 25 ≤ Nat.card {x // I x} + 3*m
  pentagons : (Finset.univ.filter (fun x => I x ∧ G.degree x = 5)).card ≤ p
  frontier_edges : 2*m ≤ Nat.card
    (G.induce (SourceRegionFrontier.boundary rotation side : Set X)).edgeSet
  budget : 3 * Nat.card {x // I x} + 3 ≤ Nat.card (G.induce {x | I x}).edgeSet + p + 2*m
  exact_budget : 3 * Nat.card {x // I x} + 3 + Nat.card
      (G.induce (SourceRegionFrontier.boundary rotation side : Set X)).edgeSet =
    Nat.card (G.induce {x | I x}).edgeSet +
      (Finset.univ.filter (fun x => I x ∧ G.degree x = 5)).card + 4*m
  hub : I root
  component : 7 ≤ Nat.card {x // SourceTightRegionComponent.component G I root hub x}
  six : G.degree root = 6
  star_inside : ∀ x, G.Adj root x → I x
  star_six : ∀ x, G.Adj root x → G.degree x = 6

variable (sphere : SphericalSixStarSupply.Sphere G rotation)
  (originalDegrees : ∀ x, G.degree x = 5 ∨ G.degree x = 6)
  (geometry : Geometry R) (remaining : NativeSimpleSaturatedFrontier.Residual R core)
  (A : OriginalLowOddAncestry.Data G R core)
  (readback : ∀ v, v ≠ core → q (A.vertex v) = v)
  (onto : Function.Surjective q) (observed : G.map q = rotationPrimalGraph R)
  (single : SourceConnectedFibres.SingleCore q core)
  (fibres : SourceConnectedFibres.Connected G q)
  (large : 7 ≤ Nat.card {x // q x = core})
  (remote : ∀ v, v ≠ core → ¬ (rotationPrimalGraph R).Adj core v → 5 ≤ degree R v)
  (odd : (NativeCoreParity.oddOutside R core).card ≤ 12)
  (domain : WheelGeometricDomain.Data rotation) (d : G.Dart) (six : G.degree d.fst = 6)
  (profile : ∀ i : EvenWheelBoundaryReading.Index 1,
    G.degree (EvenWheelBoundaryReading.petal rotation d i) = 6)
  (marked : ∀ x ∈ (CoreWheelEntry.occurrence rotation domain d six profile
    (by decide : Even 6)).cluster, q x = core)

local notation "P" => CoreWheelEntry.occurrence rotation domain d six profile (by decide : Even 6)
local notation "m" => Finset.card (threes R core)
local notation "p" => Finset.card (SourceCollapsedRegionAccount.pentagons (G := G) q core)

include sphere originalDegrees geometry remaining readback onto observed single fibres large
  remote odd marked in
theorem supplied : Frame rotation R core q (P).hub p m := by
  obtain ⟨positive,_,full,coreDegree⟩ :=
    NativeSimpleSaturatedFrontier.remaining_cases R core geometry odd remaining
  have near : ∀ v ∈ threes R core, (rotationPrimalGraph R).Adj core v := by
    intro v member
    obtain ⟨away,three⟩ := (Finset.mem_filter.mp member).2
    by_contra absent
    have lower := remote v away absent
    omega
  have three : ∀ v ∈ threes R core, degree R v = 3 :=
    fun _ member => (Finset.mem_filter.mp member).2.2
  have independent : ∀ u ∈ threes R core, ∀ v ∈ threes R core,
      ¬ (rotationPrimalGraph R).Adj u v := by
    intro u first v last edge
    have high := remaining.isolated u (Finset.mem_filter.mp first).2.1 (three u first)
      v (Finset.mem_filter.mp last).2.1 edge
    have low := three v last
    omega
  obtain ⟨F⟩ := NativeEarBatch.supplied R (threes R core) geometry three independent
  let project := SourceJointEarAbsorption.project R (threes R core) F core
    (SourceJointEarColouring.core_kept R core)
  let marker := SourceJointEarAbsorption.marker R (threes R core) F core
    (SourceJointEarColouring.core_kept R core)
  have simpleNew := SourceJointEarAbsorption.simple R (threes R core) F remaining.simple
  have ontoNew := (SourceJointEarAbsorption.onto R (threes R core) F core
    (SourceJointEarColouring.core_kept R core)).comp onto
  have graphNew := SourceJointEarAbsorption.source_graph R (threes R core) F core
    (SourceJointEarColouring.core_kept R core) geometry three near G q observed
  have fibresNew := SourceJointEarAbsorption.source_fibres R (threes R core) F core
    (SourceJointEarColouring.core_kept R core) near G q observed fibres
  have singleNew := SourceJointEarAbsorption.source_single R (threes R core) F core
    (SourceJointEarColouring.core_kept R core) q single
  have equal := SourceEarCoreBoundary.side_eq R core q F
  have shores := NativeSourceConnectedShore.both F.map F.geometry G (project ∘ q) graphNew ontoNew
    fibresNew marker
  rw [← equal] at shores
  have exteriorSide : (G.induce {x | ¬ side x}).Connected := by
    have same : {x | (project ∘ q) x ≠ marker} = {x | ¬ side x} := by
      ext x
      exact not_congr (congrFun equal x).symm.to_iff
    rw [← same]
    exact shores.2
  have coreNew := SourceJointEarAbsorption.core_degree R (threes R core) F core
    (SourceJointEarColouring.core_kept R core) near coreDegree
  change degree F.map marker = m+6 at coreNew
  have enough := SourceLowOddColouring.outside_card F.map marker (project ∘ q) simpleNew
    ontoNew singleNew
  have opposite : 7 ≤ Nat.card {x // ¬ side x} := by
    have same : (fun x => (project ∘ q) x ≠ marker) = fun x => ¬ side x := by rw [equal]
    rw [same] at enough
    omega
  have exactCount := SourceEarBoundaryNormal.exact_boundary rotation sphere originalDegrees R core
    remaining.degrees q A readback F geometry remaining.simple onto observed single fibres near
    independent full coreDegree
  have newPentagons :
      (SourceCollapsedRegionAccount.pentagons (G := G) (project ∘ q) marker).card = m :=
    exactCount.1
  have account := SourceCollapsedRegionAccount.account rotation sphere F.map marker F.geometry
    simpleNew (project ∘ q) ontoNew graphNew singleNew originalDegrees
  have tight : Nat.card (G.induce {x | side x}).edgeSet + (2*m+3) =
      3 * Nat.card {x // side x} := by
    rw [← equal] at account
    change Nat.card (G.induce {x | side x}).edgeSet + degree F.map marker +
      (SourceCollapsedRegionAccount.pentagons (G := G) (project ∘ q) marker).card =
        3 * Nat.card {x // side x} + 3 at account
    omega
  have boundary := (SourceEarBoundaryUnbranched.supplied rotation sphere originalDegrees R core
    remaining.degrees q A readback F geometry remaining.simple onto observed single fibres near
    independent full coreDegree).2.2
  rw [← equal] at boundary exactCount
  have edges := SourceRegionFrontier.boundary_edges rotation sphere side
  have exits := SourceFaceFrontier.exits_card rotation sphere
    (NativeFiveSixDual.low originalDegrees) (SourceRegionEuler.faces rotation side)
  have boundaryEdges : 2*m ≤ Nat.card
      (G.induce (SourceRegionFrontier.boundary rotation side : Set X)).edgeSet := by omega
  have closed : ∀ x, I x → ∀ y, G.Adj x y → side y := by
    intro x member y edge
    by_contra outside
    have atCore := SourceRetainedWheelCurvature.interior_core rotation sphere originalDegrees
      R core remaining q A readback observed single near independent x member
    have onBoundary := SourceEarHingeSupply.boundary_of_exterior rotation sphere originalDegrees
      R core remaining.degrees q A readback F geometry remaining.simple onto observed single
      fibres near independent full coreDegree (by omega) x y atCore edge outside
    exact member.2 (Finset.mem_filter.mp onBoundary).1
  have pentagonSubset : Finset.univ.filter (fun x => I x ∧ G.degree x = 5) ⊆
      SourceCollapsedRegionAccount.pentagons (G := G) q core := by
    intro x member
    obtain ⟨within,five⟩ := (Finset.mem_filter.mp member).2
    simp only [SourceCollapsedRegionAccount.pentagons,Finset.mem_filter,
      Finset.mem_univ,true_and]
    exact ⟨SourceRetainedWheelCurvature.interior_core rotation sphere originalDegrees R core
      remaining q A readback observed single near independent x within,five⟩
  have pentagonCount := Finset.card_le_card pentagonSubset
  have many : 2 ≤ Nat.card {x // side x} := by
    have old := SourceRegionFrontier.vertex_partition rotation side
    have inner := SourceRetainedWheelInterior.geometric originalDegrees R core remaining.degrees
      q A readback remaining.simple observed single rotation sphere domain d six profile marked
    omega
  have budget := SourceBoundaryInteriorBudget.budget rotation originalDegrees side shores.1 many m
    tight boundary boundaryEdges closed
  have exactBudget := SourceBoundaryInteriorBudget.exact_budget rotation originalDegrees side
    shores.1 many m tight boundary closed
  have lower := SourceEarHingeBudget.interior_lower rotation sphere originalDegrees R core
    remaining.degrees q A readback F geometry remaining.simple onto observed single fibres near
    independent full coreDegree (by omega) domain d six profile marked
  have exterior := SourceRegionFrontier.exterior_connected rotation sphere side exteriorSide
  have otherEnough : 7 ≤ Nat.card {x // ¬ I x} := by
    let embed : {x // ¬ side x} → {x // ¬ I x} := fun x =>
      ⟨x.val,fun member => x.property member.1⟩
    have injective : Function.Injective embed := by
      intro a b same
      exact Subtype.ext (congrArg (fun x : {x // ¬ I x} => x.val) same)
    exact opposite.trans (Nat.card_le_card_of_injective embed injective)
  have freeWithin : ∀ i, side ((P).free i) := by
    apply SourceRetainedWheelInterior.free_within originalDegrees R core remaining.degrees q A
      readback remaining.simple observed single P marked
    intro i
    obtain ⟨a,b,_,first,last,_,different,_,_,atA,atB,_⟩ :=
      CoreWheelEntry.triple rotation domain d six profile (by decide : Even 6) i
    exact ⟨a,b,different,first,last,marked a atA,marked b atB⟩
  have hub := SourceWheelInteriorComponent.hub_interior rotation sphere R core q P marked
  refine ⟨exterior,otherEnough,lower,pentagonCount,boundaryEdges,by omega,exactBudget,hub,
    SourceWheelInteriorComponent.component_count rotation sphere R core q P marked freeWithin rfl,
    ?_,?_,?_⟩
  · exact six
  · intro x edge
    obtain ⟨i,rfl⟩ := (P).hub_adj x |>.mp edge
    exact SourceWheelInteriorComponent.petal_interior rotation sphere R core q P marked freeWithin i
  · intro x edge
    obtain ⟨i,rfl⟩ := (P).hub_adj x |>.mp edge
    exact profile i

end
end FourColor.SourceRetainedWheelInteriorFrame
