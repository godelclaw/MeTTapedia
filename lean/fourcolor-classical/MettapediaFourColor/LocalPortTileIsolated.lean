import MettapediaFourColor.LocalPortTwoExclusion
import MettapediaFourColor.LocalPortTileShort

/-!
# An isolated high vertex has score at least eight

If the score is lower, three hexagons use six units. A marked
edge would need two more, so no three fives occur in a row.
Select the reconstruction from the three distances.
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
local instance shortTileEq (A : Type*) : DecidableEq A := Classical.typeDecidableEq A
local instance shortTileAdj {W : Type*} (H : SimpleGraph W) : DecidableRel H.Adj :=
  Classical.decRel _
attribute [-instance]
  GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype

local instance shortTileN {W : Type*} [Finite W] (H : SimpleGraph W) (v : W) :
    Fintype (H.neighborSet v) :=
  Fintype.ofFinite _

variable {B : Type} [Fintype B] [DecidableEq B] (A : Hypermap B)
  (small : A.MinimalCounterExample) (pt : B)

local instance shortTileF : Fintype (OrbitFace (original A small pt).toRotationSystem) :=
  Fintype.ofFinite _

local notation "G" => dualGraph A small pt
local notation "R" => rotation (original A small pt) (native A small pt)

theorem read_row {n : ℕ} (d : (G).Dart) (deg : (G).degree d.fst = n + 5)
    (big : 7 ≤ (G).degree d.fst) (cheap : Budget.score G d.fst ≤ 11) :
    let p := Tile.degrees (n := n) R d
    p 0 = (G).degree d.snd ∧ (∑ i, Tile.c p i) = Budget.other G d.fst ∧
      ∃ t w, Tile.Cover p t w ∧ Budget.score G d.fst = 2 * Budget.other G d.fst + ∑ i, w i := by
  let geo := Native.geometry (original A small pt) (native A small pt)
  have need : Tile.Middle G d.fst := fun x f e => second_high A small pt f e
  have b := Tile.read_cheap geo d deg big need cheap
  let f := fun v => if (G).degree v = 5 then 0 else 1
  refine ⟨?_,?_,⟨_,_,b,?_⟩⟩
  · change (G).degree (WheelNeighborhood.around R d 0).snd = _
    rw [WheelNeighborhood.around,pow_zero]
    rfl
  · change (∑ i : Index n, f (petal R d i)) = _
    rw [Tile.sum_spokes geo d deg f,Budget.row,Finset.card_filter]
    simp only [f,ite_not]
  rw [Tile.sum_spokes geo d deg (Budget.fee G d.fst)]
  rfl

theorem read_shift {n : ℕ} (d : (G).Dart) (deg : (G).degree d.fst = n + 5)
    {u : Index n → ℕ} (showing : Tile.Shows (Tile.degrees R d) u) :
    ∃ e : (G).Dart, (G).degree e.fst = n + 5 ∧
      ∀ i, (G).degree (petal R e (-i)) = u i + 4 := by
  obtain ⟨j,r⟩ := showing
  refine ⟨WheelNeighborhood.around R d (-j).val,by rw [WheelNeighborhood.around_fst]; exact deg,?_⟩
  intro i
  rw [shift R (MinimalExceptionalEmbedding.cyclic _ _) d deg]
  exact r i

theorem short_matched {n : ℕ} (d : (G).Dart) (deg : (G).degree d.fst = n + 5)
    {u : Index n → ℕ} {q : Finset (Index n)} (a : Tile.Matched u q)
    (showing : Tile.Shows (Tile.degrees R d) u) : False := by
  obtain ⟨e,size,read⟩ := read_shift A small pt d deg showing
  apply exclude A small pt e size q _ a.2.1 a.1
  intro i
  have eq := read (-i)
  rw [neg_neg,a.2.2] at eq
  by_cases h : i ∈ q ∨ i - 1 ∈ q
  · rw [ite_eq_left h] at eq ⊢
    exact eq
  rw [ite_eq_right h] at eq ⊢
  exact eq

theorem short_row {n : ℕ} (d : (G).Dart) (deg : (G).degree d.fst = n + 5)
    (big : 7 ≤ n + 5) (endpt : n + 5 ≤ 9)
    (first : Tile.degrees (n := n) R d 0 = 6)
    (low : ∀ i : Index n, Tile.degrees R d i = 5 ∨ Tile.degrees R d i = 6)
    (three : (∑ i : Index n, Tile.c (Tile.degrees R d) i) = 3)
    (narrow : Tile.Narrow (Tile.degrees (n := n) R d)) : False := by
  rcases show n = 2 ∨ n = 3 ∨ n = 4 by omega with rfl|rfl|rfl
  · rcases Tile.seven first low three narrow with matched|special
    · exact short_matched A small pt d deg Tile.seven_pairs matched
    obtain ⟨e,size,read⟩ := read_shift A small pt d deg special
    exact partition_rule A small pt Partition.Rim5656556.order Partition.Rim5656556.valid
      Partition.Rim5656556.solve e size read
  · obtain ⟨e,size,read⟩ := read_shift A small pt d deg (Tile.eight first low three narrow)
    have profile := Tile.profile Tile.eight_single (by decide)
    have nz : NeZero (∑ i, Tile.oneSingle i) := ⟨by decide +kernel⟩
    exact ribbon_rule A small pt profile e size read
  exact short_matched A small pt d deg Tile.nine_pairs (Tile.nine first low three narrow)

theorem isolated_score (v : OrbitFace (original A small pt).toRotationSystem)
    (big : 7 ≤ (G).degree v)
    (low : ∀ w, (G).Adj v w → (G).degree w ≤ 6) : 8 ≤ Budget.score G v := by
  by_contra! h
  have spare := three_sixes A small pt v low
  obtain ⟨y,_,vy,_,_,hy,_⟩ := separated_neighbours A small pt v
  let d : (G).Dart := ⟨(v,y),vy⟩
  let n := (G).degree v - 5
  have size : (G).degree d.fst = n + 5 := (Nat.sub_add_cancel (by omega : 5 ≤ (G).degree v)).symm
  have cheap : Budget.score G v ≤ 11 := by omega
  obtain ⟨first,count,t,w,b,eq⟩ := read_row A small pt d size big cheap
  change Budget.score G v = 2 * Budget.other G v + _ at eq
  change (∑ i : Index n, Tile.c (Tile.degrees R d) i) = Budget.other G v at count
  have few : (∑ i, w i) ≤ 1 := by omega
  obtain ⟨_,narrow,bound⟩ := Tile.no_middle b few
  apply short_row A small pt d size (by dsimp [n]; omega) (by omega) _ _ (by omega) narrow
  · rw [first]
    have ge := ReferenceCurvatureLocalization.minimum_degree A small pt y
    have le := low y vy
    change (G).degree y = 6
    omega
  intro i
  have ge := b.low i
  have le : Tile.degrees R d i ≤ 6 := low _ (EvenWheelBoundaryReading.petal_adjacent R d i)
  omega

end
end FourColor.Augment.Local.Port.Wheel
