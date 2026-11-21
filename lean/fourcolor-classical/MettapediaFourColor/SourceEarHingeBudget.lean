import MettapediaFourColor.SourceEarHingeGeometry
import MettapediaFourColor.SourceRetainedWheelInterior
import MettapediaFourColor.CoreWheelFootprint

/-!
# The retained wheel forces a quantitative strict interior

The exterior incidences require at least six minus the ear count boundary
hinges with three exterior neighbours. Each such hinge has only one old
core neighbour and therefore lies outside the retained wheel footprint.
Its nineteen actual vertices give an interior bound after subtracting
the literal alternating frontier. No colouring is assumed or selected.
-/
namespace FourColor.SourceEarHingeBudget

open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open GoertzelV24FaceOrbitIncidence GoertzelV24FaceDualConnectedness
open EulerianSphere NativeThreeFringeSupply
open scoped BigOperators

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
  (originalDegrees : ∀ x, G.degree x = 5 ∨ G.degree x = 6)
  (R : RotationSystem.{0, 0, 0} V E) (core : V)
  (degrees : ∀ v, v ≠ core → degree R v = 3 ∨ degree R v = 5 ∨ degree R v = 6)
  (q : X → V) (A : OriginalLowOddAncestry.Data G R core)
  (readback : ∀ v, v ≠ core → q (A.vertex v) = v)
  (F : NativeEarBatch.Form R (threes R core))
  (geometry : Geometry R) (simple : NativeSimpleCore.Simple R)
  (onto : Function.Surjective q) (observed : G.map q = rotationPrimalGraph R)
  (single : SourceConnectedFibres.SingleCore q core)
  (fibres : SourceConnectedFibres.Connected G q)
  (near : ∀ v ∈ threes R core, (rotationPrimalGraph R).Adj core v)
  (independent : ∀ u ∈ threes R core, ∀ v ∈ threes R core,
    ¬ (rotationPrimalGraph R).Adj u v)
  (full : (NativeCoreParity.oddOutside R core).card = 12)
  (coreDegree : degree R core = 2 * (threes R core).card + 6)
  (large : 2 ≤ Nat.card {x // q x = core})

local notation "side" => SourceEarCoreBoundary.region R core q
local notation "B" => SourceEarCoreBoundary.boundary rotation R core q
local notation "free" => SourceRegionFaceSupply.outsideDarts (G := G) side

def hinges : Finset X := (B).filter (fun x => (free x).card = 3)

include F sphere originalDegrees degrees readback geometry simple onto observed single fibres
  near independent full coreDegree large in
theorem exterior_total : (threes R core).card+6 ≤ ∑ x : ↥B, (free x.val).card := by
  have parents := SourceEarHingeSupply.unique_parent originalDegrees R core degrees q A readback
    simple observed single
  let parent (v : ↥(SourceEarHingeSupply.rim R core)) : X :=
    (parents v.val v.property).choose
  have atParent (v : ↥(SourceEarHingeSupply.rim R core)) :
      G.Adj (A.vertex v.val) (parent v) ∧ q (parent v) = core :=
    (parents v.val v.property).choose_spec.1
  have outside (v : ↥(SourceEarHingeSupply.rim R core)) : ¬ side (A.vertex v.val) := by
    obtain ⟨neighbour,notEar⟩ := Finset.mem_sdiff.mp v.property
    have edge := ((rotationPrimalGraph R).mem_neighborFinset core v.val).mp neighbour
    change ¬ (q (A.vertex v.val) = core ∨ q (A.vertex v.val) ∈ threes R core)
    rw [readback v.val edge.ne.symm]
    exact fun bad => bad.elim edge.ne.symm notEar
  have onBoundary (v : ↥(SourceEarHingeSupply.rim R core)) : parent v ∈ B :=
    SourceEarHingeSupply.boundary_of_exterior rotation sphere originalDegrees R core degrees
      q A readback F geometry simple onto observed single fibres near independent full coreDegree
      large _ _ (atParent v).2 (atParent v).1.symm (outside v)
  let encode : ↥(SourceEarHingeSupply.rim R core) → Σ x : ↥B, ↥(free x.val) := fun v =>
    ⟨⟨parent v,onBoundary v⟩,⟨⟨(parent v,A.vertex v.val),(atParent v).1.symm⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,rfl,outside v⟩⟩⟩
  have injective : Function.Injective encode := by
    intro u v same
    have last := congrArg (fun z : Σ x : ↥B, ↥(free x.val) => z.2.val.snd) same
    exact Subtype.ext (A.injective last)
  have bound := Fintype.card_le_of_injective encode injective
  simp only [Fintype.card_sigma,Fintype.card_coe] at bound
  rwa [SourceEarHingeSupply.rim_count R core simple near coreDegree] at bound

include F sphere originalDegrees degrees readback geometry simple onto observed single fibres
  near independent full coreDegree large in
theorem hinge_count : 6 ≤ (threes R core).card + (hinges rotation R core q).card := by
  have total := exterior_total rotation sphere originalDegrees R core degrees q A readback F
    geometry simple onto observed single fibres near independent full coreDegree large
  have terms (x : ↥B) : (free x.val).card ≤
      2 + (if (free x.val).card = 3 then 1 else 0) := by
    have upper := SourceEarHingeSupply.exterior_upper rotation sphere originalDegrees R core
      degrees q A readback F geometry simple onto observed single fibres near independent
      full coreDegree large x.val x.property
    split_ifs <;> omega
  have sum := Finset.sum_le_sum (s := (Finset.univ : Finset ↥B)) (fun x _ => terms x)
  rw [Finset.sum_add_distrib] at sum
  have count : (∑ x : ↥B, if (free x.val).card = 3 then (1 : ℕ) else 0) =
      (hinges rotation R core q).card := by
    exact (Finset.sum_coe_sort B (fun x : X =>
      if (free x).card = 3 then (1 : ℕ) else 0)).trans
        (Finset.sum_boole (R := ℕ) (fun x => (free x).card = 3) B)
  rw [count] at sum
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_coe,smul_eq_mul] at sum
  have size := SourceEarCoreBoundary.count rotation sphere originalDegrees R core degrees q A
    readback F geometry simple onto observed single fibres near independent full coreDegree
  omega

variable (domain : WheelGeometricDomain.Data rotation) (d : G.Dart) (six : G.degree d.fst = 6)
  (profile : ∀ i : EvenWheelBoundaryReading.Index 1,
    G.degree (EvenWheelBoundaryReading.petal rotation d i) = 6)
  (marked : ∀ x ∈ (CoreWheelEntry.occurrence rotation domain d six profile
    (by decide : Even 6)).cluster, q x = core)

local notation "P" => CoreWheelEntry.occurrence rotation domain d six profile (by decide : Even 6)
local notation "T" =>
  CoreWheelFootprint.footprint rotation domain d six profile (by decide : Even 6)
local notation "U" => SourceRegionFrontier.boundary rotation side
local notation "I" => SourceRegionFrontier.interior rotation side

include F sphere originalDegrees degrees readback geometry simple onto observed single fibres
  near independent full coreDegree large marked in
theorem interior_lower : 25 ≤ Nat.card {x // I x} + 3*(threes R core).card := by
  have within : ∀ x ∈ T, side x := by
    intro x member
    rcases Finset.mem_union.mp member with rigid | onFree
    · exact Or.inl (marked x (CoreWheelFootprint.rigid_in_cluster rotation domain d six profile
        (by decide) x rigid))
    · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp onFree
      apply SourceRetainedWheelInterior.free_within originalDegrees R core degrees q A readback
        simple observed single P marked _ i
      intro j
      obtain ⟨a,b,_,first,last,_,different,_,_,atA,atB,_⟩ :=
        CoreWheelEntry.triple rotation domain d six profile (by decide : Even 6) j
      exact ⟨a,b,different,first,last,marked a atA,marked b atB⟩
  have missed : hinges rotation R core q ⊆ U \ T := by
    intro x member
    obtain ⟨boundary,three⟩ := Finset.mem_filter.mp member
    refine Finset.mem_sdiff.mpr ⟨(Finset.mem_filter.mp boundary).1,?_⟩
    intro onWheel
    obtain ⟨_,_,_,_,_,_,_,_,t,_,_,only⟩ :=
      SourceEarHingeGeometry.star rotation sphere originalDegrees R core degrees q A readback F
        geometry simple onto observed single fibres near independent full coreDegree large
        x boundary three
    obtain ⟨a,b,different,first,last,atA,atB⟩ :=
      CoreWheelFootprint.two_contacts rotation domain d six profile (by decide) x onWheel
    exact different ((only a (marked a atA) first).trans (only b (marked b atB) last).symm)
  have inside : T \ U ⊆ Finset.univ.filter I := by
    intro x member
    obtain ⟨onWheel,offBoundary⟩ := Finset.mem_sdiff.mp member
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,within x onWheel,offBoundary⟩
  have missCount := Finset.card_le_card missed
  have insideCount := Finset.card_le_card inside
  have first := Finset.card_sdiff_add_card_inter T U
  have second := Finset.card_sdiff_add_card_inter U T
  have inter : (U ∩ T).card = (T ∩ U).card := by rw [Finset.inter_comm]
  have boundary := (SourceEarBoundaryUnbranched.supplied rotation sphere originalDegrees R core
    degrees q A readback F geometry simple onto observed single fibres near independent full
    coreDegree).2.2
  rw [← SourceEarCoreBoundary.side_eq R core q F] at boundary
  have footprint := CoreWheelFootprint.footprint_card rotation domain d six profile
    (by decide : Even 6)
  have hinges := hinge_count rotation sphere originalDegrees R core degrees q A readback F
    geometry simple onto observed single fibres near independent full coreDegree large
  have cardinality : (Finset.univ.filter I).card = Nat.card {x // I x} := by
    simp only [Nat.card_eq_fintype_card,Fintype.card_subtype]
  change (U).card = 2*(threes R core).card at boundary
  rw [cardinality] at insideCount
  norm_num at footprint
  omega

end
end FourColor.SourceEarHingeBudget
