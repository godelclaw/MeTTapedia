import MettapediaFourColor.LocalPortTwoHot
import MettapediaFourColor.LocalPortTwoGaps

/-!
# Reading the tight pair on the sphere

Start at the unique six. The two high neighbours are consecutive.
For either one, the other face on the shared edge is a five. Its
next neighbour on this rim is a five that pays nothing.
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
local instance wingRefEq (A : Type*) : DecidableEq A := Classical.typeDecidableEq A
local instance wingRefAdj {W : Type*} (H : SimpleGraph W) : DecidableRel H.Adj :=
  Classical.decRel _
attribute [-instance]
  GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype

local instance wingRefN {W : Type*} [Finite W] (H : SimpleGraph W) (v : W) :
    Fintype (H.neighborSet v) :=
  Fintype.ofFinite _

variable {B : Type} [Fintype B] [DecidableEq B] (A : Hypermap B)
  (small : A.MinimalCounterExample) (pt : B)

local instance wingRefF : Fintype (OrbitFace (original A small pt).toRotationSystem) :=
  Fintype.ofFinite _

local notation "G" => dualGraph A small pt

local notation "R" => rotation (original A small pt) (native A small pt)
open CurvatureSixStarSupply




theorem score_row {n : ℕ} (d : (G).Dart) (deg : (G).degree d.fst = n + 5)
    (big : 7 ≤ (G).degree d.fst) (low : Budget.score G d.fst ≤ 11) :
    let p := Tile.degrees (n := n) R d
    let w := fun i : Index n => Budget.fee G d.fst (petal R d i)
    ∃ t, Tile.Cover p t w ∧ 2 * (∑ i, Tile.c p i) + (∑ i, w i) = Budget.score G d.fst ∧
      (∑ i, Tile.hot p i) = Budget.contacts G d.fst ∧
      (∑ i, Tile.c p i) = Budget.other G d.fst := by
  let geo := Native.geometry (original A small pt) (native A small pt)
  have need : Tile.Middle G d.fst := fun x f e => second_high A small pt f e
  have b := Tile.read_cheap geo d deg big need low
  have eq := (read_row A small pt d deg big low).2.1
  refine ⟨_,b,?_,?_,eq⟩
  · rw [eq,Tile.sum_spokes geo d deg (Budget.fee G d.fst)]
    rfl
  let f := fun v => if 7 ≤ (G).degree v then 1 else 0
  change (∑ i : Index n, f (petal R d i)) = _
  rw [Tile.sum_spokes geo d deg f]
  unfold f Budget.contacts
  rw [← Finset.card_filter]
  congr 1
  ext x
  simp [high,and_comm,adj_comm]

theorem eight_start {x : OrbitFace (original A small pt).toRotationSystem} (big : 7 ≤ (G).degree x)
    (low : Budget.score G x = 8) (two : 2 ≤ Budget.contacts G x) :
    (G).degree x = 7 ∧ ∃ s, (G).Adj x s ∧ (G).degree s = 6 := by
  obtain ⟨u,adj⟩ : ∃ u, (G).Adj x u := (degree_pos_iff_exists_adj G x).mp (by omega)
  let d : (G).Dart := ⟨(x,u),adj⟩
  let n := (G).degree x - 5
  have deg : (G).degree d.fst = n + 5 := (Nat.sub_add_cancel (by omega : 5 ≤ (G).degree x)).symm
  obtain ⟨t,b,e,h,_⟩ := score_row A small pt d deg big (low.le.trans (by decide))
  change _ = Budget.score G x at e
  rw [low] at e
  have hi : 2 ≤ ∑ i, Tile.hot (Tile.degrees (n := n) R d) i := h.symm ▸ two
  obtain ⟨size,two',three,_⟩ := Tile.two_hot b (deg ▸ big) hi e.le
  refine ⟨deg.trans size,?_⟩
  by_contra! no
  have eq : Tile.hot (Tile.degrees (n := n) R d) = Tile.c (Tile.degrees R d) := by
    funext i
    have low' := b.low i
    have ne : Tile.degrees R d i ≠ 6 := no _ (EvenWheelBoundaryReading.petal_adjacent R d i)
    unfold Tile.hot Tile.c
    split_ifs <;> omega
  rw [eq] at two'
  omega

theorem eight_wing {x y : OrbitFace (original A small pt).toRotationSystem}
    (big : 7 ≤ (G).degree x) (second : 7 ≤ (G).degree y)
    (xy : (G).Adj x y) (low : Budget.score G x = 8) (two : 2 ≤ Budget.contacts G x) :
    (∃ z, (G).Adj x z ∧ (G).Adj y z ∧ 7 ≤ (G).degree z) ∧
    (∃ p, (G).Adj x p ∧ (G).Adj y p ∧ (G).degree p = 5) ∧
    ∀ p, (G).Adj x p → (G).Adj y p → (G).degree p = 5 →
      ∃ a, (G).Adj x a ∧ (G).Adj p a ∧ (G).degree a = 5 ∧ Budget.fee G x a = 0 := by
  obtain ⟨deg,s,adj,six⟩ := eight_start A small pt big low two
  let d : (G).Dart := ⟨(x,s),adj⟩
  have size : (G).degree d.fst = 2 + 5 := deg
  obtain ⟨t,b,e,h,_⟩ := score_row A small pt d size big (low.le.trans (by decide))
  change _ = Budget.score G x at e
  rw [low] at e
  have start : Tile.degrees R d (0 : Index 2) = 6 :=
    (read_row A small pt d size big (by change Budget.score G x ≤ 11; omega)).1.trans six
  have hi : 2 ≤ ∑ i, Tile.hot (Tile.degrees (n := 2) R d) i := h.symm ▸ two
  obtain ⟨_,_,other,paid⟩ := Tile.two_hot b (by decide) hi e.le
  obtain ⟨d1,w1,d2,d3,d4,d5,d6,w6,_⟩ :=
    Tile.central_six b hi (Tile.exact_help b (by omega)) start
  let geo := Native.geometry (original A small pt) (native A small pt)
  let r : Index 2 → OrbitFace (original A small pt).toRotationSystem := petal R d
  have spoke (i) : (G).Adj x (r i) := EvenWheelBoundaryReading.petal_adjacent R d i
  have edge (i j) : (G).Adj (r i) (r j) ↔ i = j+1 ∨ j = i+1 :=
    (EvenWheelBoundaryReading.petal_edge_iff R d geo.cyclic size geo.triangular
      geo.triangle_facial i j).trans or_comm
  obtain ⟨i,hi⟩ := WheelNeighborhood.covers R d geo.cyclic size xy
  change r i = y at hi
  subst y
  have top : Tile.degrees R d i ≥ 7 := second
  have index : i = 3 ∨ i = 4 := by
    fin_cases i
    · exact False.elim ((by decide : ¬7 ≤ 6) (start ▸ top))
    · exact False.elim ((by decide : ¬7 ≤ 5) (d1 ▸ top))
    · exact False.elim ((by decide : ¬7 ≤ 5) (d2 ▸ top))
    · exact .inl rfl
    · exact .inr rfl
    · exact False.elim ((by decide : ¬7 ≤ 5) (d5 ▸ top))
    · exact False.elim ((by decide : ¬7 ≤ 5) (d6 ▸ top))
  rcases index with rfl|rfl
  · refine ⟨⟨r 4,spoke _,(edge _ _).mpr (.inr rfl),d4⟩,
      ⟨r 2,spoke _,(edge _ _).mpr (.inl rfl),d2⟩,?_⟩
    intro p xp yp five
    obtain ⟨j,hj⟩ := WheelNeighborhood.covers R d geo.cyclic size xp
    change r j = p at hj
    subst p
    have idx : j = 2 ∨ j = 4 := (by decide +kernel :
      ∀ k : Index 2, 3 = k+1 ∨ k = 3+1 → k = 2 ∨ k = 4) j ((edge 3 j).mp yp)
    rcases idx with rfl|rfl
    · exact ⟨r 1,spoke _,(edge _ _).mpr (.inl rfl),d1,w1⟩
    exact False.elim ((by decide : ¬7 ≤ 5) (five ▸ (show 7 ≤ (G).degree (r 4) from d4)))
  refine ⟨⟨r 3,spoke _,(edge _ _).mpr (.inl rfl),d3⟩,
    ⟨r 5,spoke _,(edge _ _).mpr (.inr rfl),d5⟩,?_⟩
  intro p xp yp five
  obtain ⟨j,hj⟩ := WheelNeighborhood.covers R d geo.cyclic size xp
  change r j = p at hj
  subst p
  have idx : j = 3 ∨ j = 5 := (by decide +kernel :
    ∀ k : Index 2, 4 = k+1 ∨ k = 4+1 → k = 3 ∨ k = 5) j ((edge 4 j).mp yp)
  rcases idx with rfl|rfl
  · exact False.elim ((by decide : ¬7 ≤ 5) (five ▸ (show 7 ≤ (G).degree (r 3) from d3)))
  exact ⟨r 6,spoke _,(edge _ _).mpr (.inr rfl),d6,w6⟩

end
end FourColor.Augment.Local.Port.Wheel
