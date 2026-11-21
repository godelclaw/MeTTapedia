import MettapediaFourColor.SourceEarCoreBoundary

/-!
# Source saturation supplies an actual six-valent hinge

In the four- and five-ear cases, the old-core frontier cannot allocate
all its exterior incidences using only two at each vertex. A supplied
frontier vertex therefore has three exterior neighbours, two distinct
selected ears and exactly one old-core neighbour. Its original degree is
six. No boundary colouring or successful exchange is assumed.
-/
namespace FourColor.SourceEarHingeSupply

open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open GoertzelV24FaceOrbitIncidence GoertzelV24FaceDualConnectedness
open EulerianSphere NativeThreeFringeSupply SourceEarCoreBoundary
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
local notation "faces" => SourceRegionEuler.faces rotation side
local notation "I" => SourceEarCoreBoundary.ears R core A
local notation "B" => SourceEarCoreBoundary.boundary rotation R core q
local notation "free" => SourceRegionFaceSupply.outsideDarts (G := G) side

omit [Fintype X] [DecidableEq X] [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
include onto fibres large in
theorem core_neighbour [Finite X] (x : X) (member : q x = core) :
    ∃ y, q y = core ∧ G.Adj x y := by
  classical
  let : Fintype X := Fintype.ofFinite X
  let : Nontrivial ({x | q x = core} : Set X) := Fintype.one_lt_card_iff_nontrivial.mp (by
    rw [← Nat.card_eq_fintype_card]
    have same : Nat.card ({x | q x = core} : Set X) = Nat.card {x // q x = core} :=
      Nat.card_congr (Equiv.refl _)
    omega)
  have connected := NativeSourceConnectedShore.core_connected G q onto fibres core
  obtain ⟨y,edge⟩ := connected.preconnected.exists_adj_of_nontrivial ⟨x,member⟩
  exact ⟨y.val,y.property,edge⟩

include F sphere originalDegrees degrees readback geometry simple onto observed single fibres
  near independent full coreDegree large in
theorem boundary_of_exterior (x y : X) (within : q x = core)
    (edge : G.Adj x y) (away : ¬ side y) : x ∈ B := by
  obtain ⟨z,inside,adjacent⟩ := core_neighbour core q onto fibres large x within
  have equal := SourceEarCoreBoundary.side_eq R core q F
  have covered := SourceEarFaceShores.covered rotation sphere originalDegrees R core degrees q A
    readback F geometry simple onto observed single fibres near independent full coreDegree
    x z
  have selected := covered
    ((SourceJointEarAbsorption.core_fibre R (threes R core) F core
      (SourceJointEarColouring.core_kept R core) (q x)).mpr (Or.inl within))
    ((SourceJointEarAbsorption.core_fibre R (threes R core) F core
      (SourceJointEarColouring.core_kept R core) (q z)).mpr (Or.inl inside)) adjacent
  simp only [← equal] at selected
  have pure : ∃ d : G.Dart, d.fst = x ∧
      dartOrbitFace rotation.toRotationSystem d ∈ faces := by
    rcases selected with forward | backward
    · exact ⟨⟨(x,z),adjacent⟩,rfl,forward⟩
    · let d : G.Dart := ⟨(z,x),adjacent.symm⟩
      refine ⟨rotation.toRotationSystem.phi d,rotation.toRotationSystem.vert_rho _,?_⟩
      simpa only [dartOrbitFace_phi_eq] using backward
  have impure := SourceRegionFaceSupply.impure_at rotation side x ⟨y,edge,away⟩
  exact Finset.mem_filter.mpr
    ⟨SourceFaceFrontier.mixed_mem rotation sphere faces x pure impure,within⟩

include F sphere originalDegrees degrees readback geometry simple onto observed single fibres
  near independent full coreDegree large in
theorem exterior_upper (x : X) (member : x ∈ B) : (free x).card ≤ 3 := by
  obtain ⟨a,first,b,second,different,adjA,adjB⟩ :=
    SourceEarCoreBoundary.two_ears rotation sphere originalDegrees R core degrees q A readback F
      geometry simple onto observed single fibres near independent full coreDegree x member
  have within := (Finset.mem_filter.mp member).2
  obtain ⟨y,atCore,adjY⟩ := core_neighbour core q onto fibres large x within
  have selected (z : X) (h : z ∈ I) : q z ∈ threes R core := by
    obtain ⟨v,inside,rfl⟩ := Finset.mem_image.mp h
    rwa [readback v (Finset.mem_filter.mp inside).2.1]
  have offA := (Finset.mem_filter.mp (selected a first)).2.1
  have offB := (Finset.mem_filter.mp (selected b second)).2.1
  have neA : a ≠ y := fun same => offA (same ▸ atCore)
  have neB : b ≠ y := fun same => offB (same ▸ atCore)
  let internal : Finset G.Dart := Finset.univ.filter (fun d => d.fst = x ∧ side d.snd)
  let da : G.Dart := ⟨(x,a),adjA⟩
  let db : G.Dart := ⟨(x,b),adjB⟩
  let dy : G.Dart := ⟨(x,y),adjY⟩
  have pairwise : da ≠ db ∧ da ≠ dy ∧ db ≠ dy := by
    refine ⟨?_,?_,?_⟩
    · exact fun same => different (congrArg (fun d : G.Dart => d.snd) same)
    · exact fun same => neA (congrArg (fun d : G.Dart => d.snd) same)
    · exact fun same => neB (congrArg (fun d : G.Dart => d.snd) same)
  have subset : {da,db,dy} ⊆ internal := by
    intro d member
    simp only [Finset.mem_insert,Finset.mem_singleton] at member
    rcases member with rfl | rfl | rfl
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,rfl,Or.inr (selected a first)⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,rfl,Or.inr (selected b second)⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,rfl,Or.inl atCore⟩
  have three : ({da,db,dy} : Finset G.Dart).card = 3 := by
    simp [pairwise.1,pairwise.2.1,pairwise.2.2]
  have enough := Finset.card_le_card subset
  rw [three] at enough
  have partition := Finset.card_filter_add_card_filter_not
    (s := Finset.univ.filter (fun d : G.Dart => d.fst = x)) (fun d => side d.snd)
  have count : internal.card + (free x).card = G.degree x := by
    simpa only [internal,SourceRegionFaceSupply.outsideDarts,Finset.filter_filter,
      SimpleGraph.dart_fst_fiber_card_eq_degree] using partition
  have upper : G.degree x ≤ 6 := by rcases originalDegrees x <;> omega
  omega

def rim : Finset V := (rotationPrimalGraph R).neighborFinset core \ threes R core

include simple near coreDegree in
theorem rim_count : (rim R core).card = (threes R core).card + 6 := by
  have subset : threes R core ⊆ (rotationPrimalGraph R).neighborFinset core := by
    intro v member
    exact ((rotationPrimalGraph R).mem_neighborFinset core v).mpr (near v member)
  have partition := Finset.card_sdiff_add_card_eq_card subset
  rw [SimpleGraph.card_neighborFinset_eq_degree] at partition
  have compare : (rotationPrimalGraph R).degree core = degree R core :=
    ((rotationPrimalGraph R).degree_instance_independent core _ _).trans
    (NativeSimpleRealization.degree R simple core)
  change (rim R core).card + _ = _ at partition
  rw [compare] at partition
  omega

omit [DecidableEq X] in
include degrees readback simple observed single originalDegrees in
theorem unique_parent (v : V) (member : v ∈ rim R core) :
    ∃! x, G.Adj (A.vertex v) x ∧ q x = core := by
  obtain ⟨neighbour,notEar⟩ := Finset.mem_sdiff.mp member
  have edge : (rotationPrimalGraph R).Adj core v :=
    ((rotationPrimalGraph R).mem_neighborFinset core v).mp neighbour
  have away := edge.ne.symm
  have graphDegree : (G.map q).degree v = (rotationPrimalGraph R).degree v := by
    let equivalence : (G.map q).neighborSet v ≃ (rotationPrimalGraph R).neighborSet v := {
      toFun := fun w => ⟨w.val,
        (congrArg (fun H : SimpleGraph V => H.Adj v w.val) observed).mp w.property⟩
      invFun := fun w => ⟨w.val,
        (congrArg (fun H : SimpleGraph V => H.Adj v w.val) observed).mpr w.property⟩
      left_inv := fun _ => Subtype.ext rfl
      right_inv := fun _ => Subtype.ext rfl }
    simpa only [SimpleGraph.card_neighborSet_eq_degree] using Fintype.card_congr equivalence
  have compare : (G.map q).degree (q (A.vertex v)) = degree R v := by
    rw [readback v away,graphDegree]
    exact ((rotationPrimalGraph R).degree_instance_independent v _ _).trans
      (NativeSimpleRealization.degree R simple v)
  have equal : (G.map q).degree (q (A.vertex v)) = G.degree (A.vertex v) := by
    rcases degrees v away with three | five | six
    · exact (notEar (Finset.mem_filter.mpr ⟨Finset.mem_univ _,away,three⟩)).elim
    · have paid : G.degree (A.vertex v) = 5 := by
        rcases A.odd v away (by rw [five]; decide) with paid | low
        · exact paid
        · omega
      rw [compare,five,paid]
    · have raw : Nat.card ((G.map q).neighborSet (q (A.vertex v))) ≤
          Nat.card (G.neighborSet (A.vertex v)) :=
        Nat.card_le_card_of_surjective
          (SourceDegreeFibre.neighbours G q core single (A.vertex v)
            (by rwa [readback v away]))
          (SourceDegreeFibre.onto G q core single (A.vertex v)
            (by rwa [readback v away]))
      have first : Nat.card ((G.map q).neighborSet (q (A.vertex v))) = 6 := by
        calc
          _ = (G.map q).degree (q (A.vertex v)) := by
            rw [Nat.card_eq_fintype_card,SimpleGraph.card_neighborSet_eq_degree]
          _ = degree R v := compare
          _ = 6 := six
      have last : Nat.card (G.neighborSet (A.vertex v)) = G.degree (A.vertex v) := by
        rw [Nat.card_eq_fintype_card,SimpleGraph.card_neighborSet_eq_degree]
      rw [first,last] at raw
      have upper : G.degree (A.vertex v) ≤ 6 := by rcases originalDegrees (A.vertex v) <;> omega
      have originalSix : G.degree (A.vertex v) = 6 := by omega
      exact compare.trans (six.trans originalSix.symm)
  apply SourceDegreeFibre.unique_core_neighbour G q core single (A.vertex v)
    (by rwa [readback v away])
  · exact ((G.map q).degree_instance_independent (q (A.vertex v)) _ _).trans
      (equal.trans (G.degree_instance_independent (A.vertex v) _ _))
  · rw [readback v away,observed]
    exact edge.symm

include F sphere originalDegrees degrees readback geometry simple onto observed single fibres
  near independent full coreDegree large in
theorem three_exterior (few : (threes R core).card ≤ 5) :
    ∃ x ∈ B, (free x).card = 3 := by
  have parents := unique_parent originalDegrees R core degrees q A readback simple observed single
  let parent (v : ↥(rim R core)) : X := (parents v.val v.property).choose
  have atParent (v : ↥(rim R core)) : G.Adj (A.vertex v.val) (parent v) ∧ q (parent v) = core :=
    (parents v.val v.property).choose_spec.1
  have outside (v : ↥(rim R core)) : ¬ side (A.vertex v.val) := by
    obtain ⟨neighbour,notEar⟩ := Finset.mem_sdiff.mp v.property
    have edge := ((rotationPrimalGraph R).mem_neighborFinset core v.val).mp neighbour
    change ¬ (q (A.vertex v.val) = core ∨ q (A.vertex v.val) ∈ threes R core)
    rw [readback v.val edge.ne.symm]
    exact fun bad => bad.elim edge.ne.symm notEar
  have onBoundary (v : ↥(rim R core)) : parent v ∈ B :=
    boundary_of_exterior rotation sphere originalDegrees R core degrees q A readback F geometry
      simple onto observed single fibres near independent full coreDegree large _ _
      (atParent v).2 (atParent v).1.symm (outside v)
  let encode : ↥(rim R core) → Σ x : ↥B, ↥(free x.val) := fun v =>
    ⟨⟨parent v,onBoundary v⟩,⟨⟨(parent v,A.vertex v.val),(atParent v).1.symm⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,rfl,outside v⟩⟩⟩
  have injective : Function.Injective encode := by
    intro u v same
    have last := congrArg (fun z : Σ x : ↥B, ↥(free x.val) => z.2.val.snd) same
    exact Subtype.ext (A.injective last)
  have bound := Fintype.card_le_of_injective encode injective
  simp only [Fintype.card_sigma,Fintype.card_coe] at bound
  have count := SourceEarCoreBoundary.count rotation sphere originalDegrees R core degrees q A
    readback F geometry simple onto observed single fibres near independent full coreDegree
  have rimSize := rim_count R core simple near coreDegree
  by_contra absent
  push Not at absent
  have terms (x : ↥B) : (free x.val).card ≤ 2 := by
    have upper := exterior_upper rotation sphere originalDegrees R core degrees q A readback F
      geometry simple onto observed single fibres near independent full coreDegree large x.val
      x.property
    have different := absent x.val x.property
    omega
  have sum := Finset.sum_le_sum (s := (Finset.univ : Finset ↥B)) (fun x _ => terms x)
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_coe,smul_eq_mul] at sum
  omega

end
end FourColor.SourceEarHingeSupply
