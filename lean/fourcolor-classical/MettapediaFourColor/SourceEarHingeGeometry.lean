import MettapediaFourColor.SourceEarHingeSupply
import Mathlib.Combinatorics.SimpleGraph.Acyclic

/-!
# A supplied hinge is a literal leaf of the old source core

The three exterior incidences exhaust a six-valent source star together
with its two selected ears and one core neighbour. Consequently removing
the hinge leaves the old core connected. This supplies an actual connected
region for a potential refined quotient, not a colouring of that quotient.
-/
namespace FourColor.SourceEarHingeGeometry

open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open GoertzelV24FaceOrbitIncidence GoertzelV24FaceDualConnectedness
open EulerianSphere NativeThreeFringeSupply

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
  (originalDegrees : ∀ v, G.degree v = 5 ∨ G.degree v = 6)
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
local notation "I" => SourceEarCoreBoundary.ears R core A
local notation "B" => SourceEarCoreBoundary.boundary rotation R core q
local notation "free" => SourceRegionFaceSupply.outsideDarts (G := G) side

include F sphere originalDegrees degrees readback geometry simple onto observed single fibres
  near independent full coreDegree large in
theorem star (x : X) (member : x ∈ B) (three : (free x).card = 3) :
    G.degree x = 6 ∧ ∃ a ∈ I, ∃ b ∈ I, a ≠ b ∧ G.Adj x a ∧ G.Adj x b ∧
      ∃ t, q t = core ∧ G.Adj x t ∧ ∀ y, q y = core → G.Adj x y → y = t := by
  obtain ⟨a,first,b,second,different,adjA,adjB⟩ :=
    SourceEarCoreBoundary.two_ears rotation sphere originalDegrees R core degrees q A readback F
      geometry simple onto observed single fibres near independent full coreDegree x member
  have atCore := (Finset.mem_filter.mp member).2
  obtain ⟨t,inside,adjT⟩ := SourceEarHingeSupply.core_neighbour core q onto fibres large x atCore
  have selected (z : X) (h : z ∈ I) : q z ∈ threes R core := by
    obtain ⟨v,inside,rfl⟩ := Finset.mem_image.mp h
    rwa [readback v (Finset.mem_filter.mp inside).2.1]
  have offA := (Finset.mem_filter.mp (selected a first)).2.1
  have offB := (Finset.mem_filter.mp (selected b second)).2.1
  have neA : a ≠ t := fun same => offA (same ▸ inside)
  have neB : b ≠ t := fun same => offB (same ▸ inside)
  let internal : Finset G.Dart := Finset.univ.filter (fun d => d.fst = x ∧ side d.snd)
  let da : G.Dart := ⟨(x,a),adjA⟩
  let db : G.Dart := ⟨(x,b),adjB⟩
  let dt : G.Dart := ⟨(x,t),adjT⟩
  have pairwise : da ≠ db ∧ da ≠ dt ∧ db ≠ dt := by
    refine ⟨?_,?_,?_⟩
    · exact fun same => different (congrArg (fun d : G.Dart => d.snd) same)
    · exact fun same => neA (congrArg (fun d : G.Dart => d.snd) same)
    · exact fun same => neB (congrArg (fun d : G.Dart => d.snd) same)
  have subset : {da,db,dt} ⊆ internal := by
    intro d member
    simp only [Finset.mem_insert,Finset.mem_singleton] at member
    rcases member with rfl | rfl | rfl
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,rfl,Or.inr (selected a first)⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,rfl,Or.inr (selected b second)⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,rfl,Or.inl inside⟩
  have count : ({da,db,dt} : Finset G.Dart).card = 3 := by
    simp [pairwise.1,pairwise.2.1,pairwise.2.2]
  have enough := Finset.card_le_card subset
  rw [count] at enough
  have partition := Finset.card_filter_add_card_filter_not
    (s := Finset.univ.filter (fun d : G.Dart => d.fst = x)) (fun d => side d.snd)
  have balance : internal.card + (free x).card = G.degree x := by
    simpa only [internal,SourceRegionFaceSupply.outsideDarts,Finset.filter_filter,
      SimpleGraph.dart_fst_fiber_card_eq_degree] using partition
  have upper : G.degree x ≤ 6 := by rcases originalDegrees x <;> omega
  have six : G.degree x = 6 := by omega
  have same : internal = {da,db,dt} := Finset.eq_of_subset_of_card_le subset (by omega) |>.symm
  refine ⟨six,a,first,b,second,different,adjA,adjB,t,inside,adjT,?_⟩
  intro y within edge
  have onList : (⟨(x,y),edge⟩ : G.Dart) ∈ internal :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _,rfl,Or.inl within⟩
  rw [same] at onList
  simp only [Finset.mem_insert,Finset.mem_singleton] at onList
  rcases onList with atA | atB | atT
  · exact (offA ((congrArg q (congrArg (fun d : G.Dart => d.snd) atA)).symm.trans within)).elim
  · exact (offB ((congrArg q (congrArg (fun d : G.Dart => d.snd) atB)).symm.trans within)).elim
  · exact congrArg (fun d : G.Dart => d.snd) atT

include F sphere originalDegrees degrees readback geometry simple onto observed single fibres
  near independent full coreDegree large in
theorem supplied (few : (threes R core).card ≤ 5) :
    ∃ x, q x = core ∧ G.degree x = 6 ∧
      (SourceRegionFaceSupply.outsideDarts (G := G)
        (SourceEarCoreBoundary.region R core q) x).card = 3 ∧
      (∃ a ∈ I, ∃ b ∈ I, a ≠ b ∧ G.Adj x a ∧ G.Adj x b) ∧
      ∃! t, q t = core ∧ G.Adj x t := by
  obtain ⟨x,member,three⟩ := SourceEarHingeSupply.three_exterior rotation sphere originalDegrees
    R core degrees q A readback F geometry simple onto observed single fibres near independent
    full coreDegree large few
  obtain ⟨six,a,first,b,second,different,adjA,adjB,t,inside,adjT,unique⟩ :=
    star rotation sphere originalDegrees R core degrees q A readback F geometry simple onto
      observed single fibres near independent full coreDegree large x member three
  exact ⟨x,(Finset.mem_filter.mp member).2,six,three,
    ⟨a,first,b,second,different,adjA,adjB⟩,t,⟨inside,adjT⟩,fun y h => unique y h.1 h.2⟩

omit F rotation sphere originalDegrees R degrees A readback geometry simple observed single
  near independent full coreDegree large [Fintype X] [DecidableEq X]
  [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
include onto fibres in
theorem remaining_core_connected [Finite X] (x : X) (within : q x = core)
    (unique : ∃! t, q t = core ∧ G.Adj x t) :
    (G.induce {y | q y = core ∧ y ≠ x}).Connected := by
  classical
  let : Fintype X := Fintype.ofFinite X
  let K := G.induce {y | q y = core}
  let root : {y | q y = core} := ⟨x,within⟩
  have connected := NativeSourceConnectedShore.core_connected G q onto fibres core
  obtain ⟨t,member,only⟩ := unique
  have one : K.degree root = 1 := by
    apply SimpleGraph.degree_eq_one_iff_existsUnique_adj.mpr
    refine ⟨⟨t,member.1⟩,member.2,?_⟩
    intro y edge
    exact Subtype.ext (only y.val ⟨y.property,edge⟩)
  have smaller := connected.induce_compl_singleton_of_degree_eq_one one
  let equivalence : (K.induce {root}ᶜ) ≃g G.induce {y | q y = core ∧ y ≠ x} := {
    toEquiv := {
      toFun := fun y => ⟨y.val.val,y.val.property,by
        intro same
        apply y.property
        exact Set.mem_singleton_iff.mpr (Subtype.ext same)⟩
      invFun := fun y => ⟨⟨y.val,y.property.1⟩,by
        intro same
        exact y.property.2 (congrArg Subtype.val (Set.mem_singleton_iff.mp same))⟩
      left_inv := fun _ => Subtype.ext (Subtype.ext rfl)
      right_inv := fun _ => Subtype.ext rfl }
    map_rel_iff' := by intros; rfl }
  exact equivalence.connected_iff.mp smaller

include F sphere originalDegrees degrees readback geometry simple onto observed single fibres
  near independent full coreDegree large in
theorem supplied_connected (few : (threes R core).card ≤ 5) :
    ∃ x, q x = core ∧ G.degree x = 6 ∧
      (SourceRegionFaceSupply.outsideDarts (G := G)
        (SourceEarCoreBoundary.region R core q) x).card = 3 ∧
      (∃ a ∈ I, ∃ b ∈ I, a ≠ b ∧ G.Adj x a ∧ G.Adj x b) ∧
      (∃! t, q t = core ∧ G.Adj x t) ∧
      (G.induce {y | q y = core ∧ y ≠ x}).Connected := by
  obtain ⟨x,within,six,three,two,unique⟩ := supplied rotation sphere originalDegrees R core
    degrees q A readback F geometry simple onto observed single fibres near independent full
    coreDegree large few
  exact ⟨x,within,six,three,two,unique,
    remaining_core_connected core q onto fibres x within unique⟩

end
end FourColor.SourceEarHingeGeometry
