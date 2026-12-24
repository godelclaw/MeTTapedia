import MettapediaFourColor.LocalPortWingCollision

/-!
# A third high contact costs at least ten

Equality in the counting bound at score nine and three high contacts
would leave one six on a seven. The two places supplied by the six
then force four fives, leaving room for only two high contacts.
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
local instance feeRefEq (A : Type*) : DecidableEq A := Classical.typeDecidableEq A
local instance feeRefAdj {W : Type*} (H : SimpleGraph W) : DecidableRel H.Adj :=
  Classical.decRel _
attribute [-instance]
  GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype

local instance feeRefN {W : Type*} [Finite W] (H : SimpleGraph W) (v : W) :
    Fintype (H.neighborSet v) :=
  Fintype.ofFinite _

variable {B : Type} [Fintype B] [DecidableEq B] (A : Hypermap B)
  (small : A.MinimalCounterExample) (pt : B)

local instance feeRefF : Fintype (OrbitFace (original A small pt).toRotationSystem) :=
  Fintype.ofFinite _

local notation "G" => dualGraph A small pt

local notation "R" => rotation (original A small pt) (native A small pt)
open FourColor.Augment.Local.Port.Dual


theorem few_contacts {x : Face (original A small pt)}
    (big : 7 ≤ (G).degree x) (low : Budget.score G x ≤ 9) :
    Budget.contacts G x ≤ 2 := by
  by_contra! high
  have cheap : Budget.score G x ≤ 11 := by omega
  obtain ⟨u,adj⟩ : ∃ u, (G).Adj x u := (degree_pos_iff_exists_adj G x).mp (by omega)
  let d : (G).Dart := ⟨(x,u),adj⟩
  let n := (G).degree x - 5
  have deg : (G).degree d.fst = n + 5 := (Nat.sub_add_cancel (by omega : 5 ≤ (G).degree x)).symm
  obtain ⟨t,b,e,h,_⟩ := score_row A small pt d deg big cheap
  change _ = Budget.score G x at e
  change _ = Budget.contacts G x at h
  dsimp only at e
  have lim := Tile.heat b
  have large : 7 ≤ n + 5 := deg ▸ big
  have size : (G).degree x = 7 := (show (G).degree x = n + 5 from deg).trans (by omega)
  have pick : ∃ s, (G).Adj x s ∧ (G).degree s = 6 := by
    by_contra! no
    have eq : Tile.hot (Tile.degrees (n := n) R d) = Tile.c (Tile.degrees R d) := by
      funext i
      have low' := b.low i
      have ne : Tile.degrees R d i ≠ 6 := no _ (EvenWheelBoundaryReading.petal_adjacent R d i)
      unfold Tile.hot Tile.c
      split_ifs <;> omega
    rw [eq] at h lim
    omega
  obtain ⟨s,xs,six⟩ := pick
  let f : (G).Dart := ⟨(x,s),xs⟩
  have len : (G).degree f.fst = 2 + 5 := size
  obtain ⟨_,cover,eq,count,_⟩ := score_row A small pt f len big cheap
  change _ = Budget.score G x at eq
  change _ = Budget.contacts G x at count
  dsimp only at eq
  have start : Tile.degrees R f (0 : Index 2) = 6 :=
    (read_row A small pt f len big cheap).1.trans six
  obtain ⟨_,_,_,_,_,_,_,_,two⟩ :=
    Tile.central_six cover (by omega) (Tile.exact_help cover (by omega)) start
  omega

end
end FourColor.Augment.Local.Port.Wheel
