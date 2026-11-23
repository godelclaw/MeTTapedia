import MettapediaFourColor.FiveRimAntiprismRecognition

/-!
# The smallest spherical five/six maps have an antiprism colouring

Twelve pentagons leave at most two hexagons when the vertex count is at
most fourteen. Either a pentagon is untouched by hexagons, so its all-five
annulus leaves just the opposite pole, or two hexagons cover disjoint
sets of six pentagons and supply the six-rim capped antiprism.
-/
namespace FourColor.SmallFiveSixBase

open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation EulerianSphere
open EvenWheelBoundaryReading (Index)
open Fin.NatCast Fin.CommRing
open scoped BigOperators

noncomputable section
attribute [local instance] Classical.propDecidable
attribute [-instance]
  GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype
set_option backward.isDefEq.respectTransparency false

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  (rotation : Data G) (sphere : SphericalSixStarSupply.Sphere G rotation)
  (degrees : ∀ v, G.degree v = 5 ∨ G.degree v = 6)

private abbrev pentagons (G : SimpleGraph V) : Finset V := SixStarCounting.defects G
private abbrev hexagons (G : SimpleGraph V) : Finset V := Finset.univ \ pentagons G

include degrees in
private theorem mem_pentagons (v : V) : v ∈ pentagons G ↔ G.degree v = 5 := by
  simp only [SixStarCounting.defects,Finset.mem_filter,Finset.mem_univ,true_and]
  rcases degrees v with five | six
  · simp [five]
  · simp [six]

private theorem mem_hexagons (v : V) : v ∈ hexagons G ↔ G.degree v = 6 := by
  simp [SixStarCounting.defects]

private theorem incidence (A B : Finset V) :
    (∑ v ∈ A, (G.neighborFinset v ∩ B).card) =
      ∑ w ∈ B, (G.neighborFinset w ∩ A).card := by
  have count (s : Finset V) (v : V) : (G.neighborFinset v ∩ s).card =
      ∑ w ∈ s, if G.Adj v w then 1 else 0 := by
    rw [Finset.sum_boole]
    congr 1
    ext w
    simp only [Finset.mem_inter,Finset.mem_filter,SimpleGraph.mem_neighborFinset,and_comm]
  simp only [count]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun v _ => by
    rw [G.adj_comm v w]

omit [DecidableEq V] in
private theorem incident_dart (v : V) (positive : 0 < G.degree v) :
    ∃ d : G.Dart, d.fst = v := by
  obtain ⟨w,edge⟩ := (G.degree_pos_iff_exists_adj v).mp positive
  exact ⟨⟨(v,w),edge⟩,rfl⟩

variable (d : G.Dart) (arity : G.degree d.fst = 0 + 5)
  (five : ∀ i : Index 0, G.degree (PuncturedStarReturns.rim rotation d i) = 5)

local notation "rotTri" => (EulerianDartGeometry.triangular rotation.toRotationSystem
  (EulerianSphere.ofSimple rotation sphere))
local notation "rim" => PuncturedStarReturns.rim rotation d (n := 0)
local notation "outer" => FiveRimAnnulus.boundary rotation d sphere.cyclic arity rotTri
local notation "kept" => FiveRimOuterReturns.keep rotation d (n := 0)

include sphere degrees arity five in
private theorem inner_bound (small : Fintype.card V ≤ 14) : Fintype.card V = 12 := by
  let B := Finset.univ.image outer
  let U := kept \ B
  have low (v : V) : 5 ≤ G.degree v := by rcases degrees v with h | h <;> omega
  have atLeast := SphericalSixStarSupply.defects_twelve G rotation sphere degrees
  have below := Finset.card_le_univ (pentagons G)
  change (pentagons G).card = 12 at atLeast
  have hexCount : (hexagons G).card = Fintype.card V - 12 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _),Finset.card_univ,atLeast]
  have profile (v : V) (_ : v ≠ d.fst) := degrees v
  have bInside : B ⊆ kept := by
    intro v member
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp member
    exact FiveRimOuterReturns.boundary_kept rotation d sphere.cyclic arity rotTri five sphere low i
  have bCard : B.card = 5 := by
    rw [Finset.card_image_of_injective _ (FiveRimAnnulus.boundary_injective rotation
      d sphere.cyclic arity rotTri five sphere low profile)]
    simp
  have kCard : (kept).card = Fintype.card V - 6 := by
    let D := insert d.fst (Finset.univ.image rim)
    have disjoint : d.fst ∉ Finset.univ.image rim := by
      rintro h
      obtain ⟨i,_,eq⟩ := Finset.mem_image.mp h
      exact (WheelNeighborhood.adjacent rotation d i).ne eq.symm
    have card : D.card = 6 := by
      have injective : Function.Injective rim :=
        WheelNeighborhood.neighbor_injective rotation d sphere.cyclic arity (by decide)
      rw [Finset.card_insert_of_notMem disjoint,Finset.card_image_of_injective _ injective]
      decide
    have eq : kept = Finset.univ \ D := by
      ext v
      simp only [D,FiveRimOuterReturns.mem_keep,Finset.mem_sdiff,Finset.mem_univ,true_and,
        Finset.mem_insert,Finset.mem_image,not_or,not_exists]
      exact and_congr_right (fun _ => forall_congr' fun _ => ne_comm)
    rw [eq,Finset.card_sdiff_of_subset (Finset.subset_univ _),Finset.card_univ,card]
  have uCard : U.card = Fintype.card V - 11 := by
    rw [Finset.card_sdiff_of_subset bInside,kCard,bCard]
    omega
  have split : B ∪ U = kept := Finset.union_sdiff_of_subset bInside
  have noCross : Disjoint B U := Finset.disjoint_sdiff
  have capture (v : V) (inside : v ∈ U) : G.neighborFinset v ⊆ kept := by
    intro w edge
    by_contra outside
    have ⟨i,hit⟩ := FiveRimOuterReturns.frontier rotation d sphere.cyclic arity rotTri five
      v (Finset.mem_sdiff.mp inside).1 w outside ((G.mem_neighborFinset _ _).mp edge)
    exact (Finset.mem_sdiff.mp inside).2 (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,hit⟩)
  have inner (v : V) (inside : v ∈ U) : 6 ≤ (G.neighborFinset v ∩ B).card + U.card := by
    have eq : G.neighborFinset v = (G.neighborFinset v ∩ B) ∪ (G.neighborFinset v ∩ U) := by
      rw [← Finset.inter_union_distrib_left,split,Finset.inter_eq_left.mpr (capture v inside)]
    have room : G.neighborFinset v ∩ U ⊆ U.erase v := by
      intro w member
      obtain ⟨edge,atU⟩ := Finset.mem_inter.mp member
      exact Finset.mem_erase.mpr ⟨((G.mem_neighborFinset _ _).mp edge).ne.symm,atU⟩
    have count := Finset.card_le_card room
    rw [Finset.card_erase_of_mem inside] at count
    have degree := G.card_neighborFinset_eq_degree v
    rw [eq,Finset.card_union_of_disjoint (Finset.disjoint_left.mpr fun w left right =>
      Finset.disjoint_left.mp noCross (Finset.mem_inter.mp left).2 (Finset.mem_inter.mp right).2)]
      at degree
    have bound := low v
    have positive := Finset.card_pos.mpr ⟨v,inside⟩
    omega
  have upper (v : V) (onRim : v ∈ B) : (G.neighborFinset v ∩ U).card ≤
      1 + if v ∈ hexagons G then 1 else 0 := by
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp onRim
    let k : ↥kept := ⟨outer i, bInside onRim⟩
    have lost := FiveRimOuterGeometry.lost_count rotation d sphere.cyclic arity rotTri five
      sphere low profile k
    change (G.neighborFinset (outer i) \ kept).card =
      (if ∃ j : Index 0, outer j = outer i then 2 else 0) at lost
    rw [ite_eq_left ⟨i,rfl⟩] at lost
    have sides : ({outer (i - 1),outer (i + 1)} : Finset V) ⊆ G.neighborFinset (outer i) ∩ B := by
      intro v member
      have fromRim : ∀ j : Index 0, outer j ∈ B :=
        fun j => Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩
      rcases Finset.mem_insert.mp member with rfl | last
      · exact Finset.mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr
          (FiveRimAnnulus.outer_last rotation d sphere.cyclic arity rotTri five i).2.1,
          fromRim _⟩
      · rw [Finset.mem_singleton.mp last]
        exact Finset.mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr
          (FiveRimAnnulus.outer_first rotation d sphere.cyclic arity rotTri five i).1,
          fromRim _⟩
    have distinct : outer (i - 1) ≠ outer (i + 1) := by
      intro same
      have indices := FiveRimAnnulus.boundary_injective rotation d sphere.cyclic arity rotTri
        five sphere low profile same
      have bad := congrArg (fun j : Index 0 => j - i) indices
      have neg : i - 1 - i = (-1 : Index 0) := by abel
      have pos : i + 1 - i = (1 : Index 0) := by abel
      rw [neg,pos] at bad
      exact (by decide : (-1 : Index 0) ≠ 1) bad
    have two := Finset.card_le_card sides
    rw [Finset.card_pair distinct] at two
    have degree := Finset.card_sdiff_add_card_inter (G.neighborFinset (outer i)) kept
    rw [G.card_neighborFinset_eq_degree,lost,← split,Finset.inter_union_distrib_left,
      Finset.card_union_of_disjoint (Finset.disjoint_left.mpr fun w left right =>
        Finset.disjoint_left.mp noCross (Finset.mem_inter.mp left).2 (Finset.mem_inter.mp right).2)]
      at degree
    rcases degrees (outer i) with first | second
    · rw [ite_eq_right (fun member => by
        have h := (mem_hexagons _).mp member
        omega)]
      omega
    · rw [ite_eq_left ((mem_hexagons _).mpr second)]
      omega
  have available : (B.filter (· ∈ hexagons G)).card ≤ (hexagons G).card :=
    Finset.card_le_card fun v member => (Finset.mem_filter.mp member).2
  have totalUpper : (∑ v ∈ B, (G.neighborFinset v ∩ U).card) ≤ 5 + (hexagons G).card := by
    calc
      _ ≤ ∑ v ∈ B, (1 + if v ∈ hexagons G then 1 else 0) := Finset.sum_le_sum upper
      _ = 5 + (B.filter (· ∈ hexagons G)).card := by
        rw [Finset.sum_add_distrib,Finset.sum_const,smul_eq_mul,mul_one,bCard,Finset.sum_boole]
        rfl
      _ ≤ _ := Nat.add_le_add_left available _
  have transferred := incidence (G := G) U B
  have totalLower := Finset.sum_le_sum (s := U) inner
  rw [Finset.sum_add_distrib,Finset.sum_const,Finset.sum_const,smul_eq_mul,smul_eq_mul,
    transferred] at totalLower
  by_contra different
  have options : Fintype.card V = 13 ∨ Fintype.card V = 14 := by omega
  rcases options with thirteen | fourteen
  · rw [thirteen] at uCard hexCount
    rw [uCard] at totalLower
    omega
  · rw [fourteen] at uCard hexCount
    rw [uCard] at totalLower
    omega

omit d arity five in
include sphere degrees in
theorem colourable (small : Fintype.card V ≤ 14) : G.Colorable 4 := by
  let H := hexagons G
  let F := H.biUnion (fun v => G.neighborFinset v)
  have twelve := SphericalSixStarSupply.defects_twelve G rotation sphere degrees
  change (pentagons G).card = 12 at twelve
  have count : H.card = Fintype.card V - 12 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _),Finset.card_univ,twelve]
  by_cases cap : ∃ v ∈ pentagons G, v ∉ F
  · obtain ⟨v,member,untouched⟩ := cap
    have hub := (mem_pentagons degrees v).mp member
    obtain ⟨d,here⟩ := incident_dart (G := G) v (by omega)
    have arity : G.degree d.fst = 0 + 5 := by rw [here,hub]
    have rimFive (i : Index 0) : G.degree (PuncturedStarReturns.rim rotation d i) = 5 := by
      rcases degrees (PuncturedStarReturns.rim rotation d i) with five | six
      · exact five
      · apply (untouched (Finset.mem_biUnion.mpr ⟨_,(mem_hexagons _).mpr six,
          (G.mem_neighborFinset _ _).mpr ?_⟩)).elim
        simpa only [here] using (EvenWheelBoundaryReading.petal_adjacent rotation d i).symm
    have size := inner_bound rotation sphere degrees d arity rimFive small
    exact FiveRimAntiprismRecognition.colourable rotation sphere degrees d arity rimFive
      (by simpa only [Nat.mul_zero,zero_add] using size)
  · have cover : pentagons G ⊆ F := fun v member => by
      by_contra absent
      exact cap ⟨v,member,absent⟩
    have budget : F.card ≤ H.card * 6 := Finset.card_biUnion_le_card_mul _ _ _ fun v mem => by
      rw [G.card_neighborFinset_eq_degree,(mem_hexagons _).mp mem]
    have enough := Finset.card_le_card cover
    have atMost := Finset.card_le_univ (pentagons G)
    have two : H.card = 2 := by omega
    have tight : Fintype.card V = 14 := by omega
    have equal : pentagons G = F := Finset.eq_of_subset_of_card_le cover (by omega)
    obtain ⟨v,member⟩ := Finset.card_pos.mp (show 0 < H.card by omega)
    have hub := (mem_hexagons _).mp member
    obtain ⟨d,here⟩ := incident_dart (G := G) v (by omega)
    have arity : G.degree d.fst = 1 + 5 := by rw [here,hub]
    have rimFive (i : Index 1) : G.degree (PuncturedStarReturns.rim rotation d i) = 5 := by
      apply (mem_pentagons degrees _).mp
      rw [equal]
      exact Finset.mem_biUnion.mpr ⟨v,member,(G.mem_neighborFinset _ _).mpr (by
        simpa only [here] using (EvenWheelBoundaryReading.petal_adjacent rotation d i))⟩
    exact FiveRimAntiprismRecognition.colourable rotation sphere degrees d arity rimFive
      (by simpa only [Nat.mul_one] using tight)

end
end FourColor.SmallFiveSixBase
