import MettapediaFourColor.LocalPortAcrossSupply
import MettapediaFourColor.LocalPortTenGaps
import MettapediaFourColor.LocalPortEightWing

/-!
# Four independent destinations from a ten of score eight

At most three non-fives would give eleven places for the ten
petals. A high petal would consume two extra places. Three sixes
then leave the single unmatched five handled by a ribbon. At four
non-fives the fee vanishes, and all four supply distinct crossings.
-/

namespace FourColor.Augment.Local.Port.Wheel
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open GoertzelV24FaceOrbitIncidence ReferenceEvenWheelExclusion
open MinimalExceptionalEmbedding (rotation)
open EvenWheelBoundaryReading (Index petal)
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
attribute [local instance] Classical.propDecidable
local instance roundRefEq (A : Type*) : DecidableEq A := Classical.typeDecidableEq A
local instance roundRefAdj {W : Type*} (H : SimpleGraph W) : DecidableRel H.Adj :=
  Classical.decRel _
attribute [-instance]
  GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype

local instance roundRefN {W : Type*} [Finite W] (H : SimpleGraph W) (v : W) :
    Fintype (H.neighborSet v) :=
  Fintype.ofFinite _

variable {B : Type} [Fintype B] [DecidableEq B] (A : Hypermap B)
  (small : A.MinimalCounterExample) (pt : B)

local instance roundRefF : Fintype (OrbitFace (original A small pt).toRotationSystem) :=
  Fintype.ofFinite _

local notation "G" => dualGraph A small pt
local notation "R" => rotation (original A small pt) (native A small pt)

open CurvatureSixStarSupply
open FourColor.Augment.Local.Port.Dual

theorem ten_other (x : Face (original A small pt)) (deg : (G).degree x = 10)
    (cost : Budget.score G x = 8) : Budget.other G x = 4 := by
  obtain ⟨y,_,vy,_,_,hy,_⟩ := separated_neighbours A small pt x
  let d : (G).Dart := ⟨(x,y),vy⟩
  have size : (G).degree d.fst = 5 + 5 := deg
  have high : 7 ≤ (G).degree d.fst := by omega
  have cheap : Budget.score G d.fst ≤ 11 := cost.le.trans (by decide)
  obtain ⟨t,b,e,h,q⟩ := score_row A small pt d size high cheap
  let p := Tile.degrees (n := 5) R d
  let w := fun i : Index 5 => Budget.fee G x (petal R d i)
  change 2 * (∑ i, Tile.c p i) + (∑ i, w i) = Budget.score G x at e
  change (∑ i, Tile.hot p i) = Budget.contacts G x at h
  change (∑ i, Tile.c p i) = Budget.other G x at q
  by_contra ne
  have heat : 10 + 2 * (∑ i, Tile.hot p i) ≤ 3 * (∑ i, Tile.c p i) + ∑ i, w i :=
    Tile.heat b
  have low (z) (adj : (G).Adj x z) : (G).degree z ≤ 6 := by
    by_contra! hz
    have := Budget.one G x z adj hz
    omega
  have enough := three_sixes A small pt x low
  have first : p 0 = 6 := by
    have h0 := (read_row A small pt d size high cheap).1
    change p 0 = (G).degree y at h0
    have lowY := low y vy
    have := b.low 0
    change 5 ≤ p 0 at this
    omega
  have sixes (i : Index 5) : p i = 5 ∨ p i = 6 := by
    have l : 5 ≤ p i := b.low i
    have r : p i ≤ 6 := low _ (EvenWheelBoundaryReading.petal_adjacent R d i)
    omega
  have gap := Tile.ten_gaps first sixes (by omega)
    (Tile.limited b.toTiling (show (∑ i, w i) ≤ 3 by omega))
  rcases gap with g|g|g
  · obtain ⟨a,l,r⟩ := read_shift A small pt d size g
    exact ribbon_rule A small pt Tile.left_shape a l r
  · obtain ⟨a,l,r⟩ := read_shift A small pt d size g
    exact ribbon_rule A small pt Tile.right_shape a l r
  obtain ⟨a,l,r⟩ := read_shift A small pt d size g
  exact ribbon_rule A small pt Tile.end_shape a l r

theorem ten_destinations (x : Face (original A small pt)) (deg : (G).degree x = 10)
    (cost : Budget.score G x = 8) :
    (Budget.destinations G x).card = 4 ∧
    (∀ v ∈ Budget.destinations G x, 7 ≤ (G).degree v ∧ v ≠ x ∧ ¬(G).Adj x v) ∧
    (∀ v ∈ Budget.destinations G x, ∀ z ∈ Budget.destinations G x, ¬(G).Adj v z) ∧
    ∀ a, (G).Adj x a → (G).degree a ≠ 5 →
      (G).degree a = 6 ∧ ∃! v, Budget.Across G x a v := by
  have geo := Native.geometry (original A small pt) (native A small pt)
  have hi : 7 ≤ (G).degree x := by omega
  have count := ten_other A small pt x deg cost
  obtain ⟨u,_,adj,_⟩ := separated_neighbours A small pt x
  let d : (G).Dart := ⟨(x,u),adj⟩
  obtain ⟨q,all⟩ := no_fee_destinations A small pt d (n := 5) deg hi
    (show Budget.score G x = 2 * Budget.other G x by omega)
    (show 3 * Budget.other G x ≤ (G).degree x + 2 by omega)
  refine ⟨q.trans count,?_,Budget.independent geo x,?_⟩
  · intro v h
    obtain ⟨a,b,c,_⟩ := Budget.away h
    exact ⟨a,b,c⟩
  intro a e ne
  have c := all _ e ne
  obtain ⟨z,edge,diff,big⟩ := second_high_six A small pt c.six e.symm
    fun _ f l => (c.sides _ f l).1
  have r := Budget.cross_of_clear geo hi c edge diff big
  exact ⟨c.six,z,r,fun _ h => h.unique geo r c.six⟩

end
end FourColor.Augment.Local.Port.Wheel
