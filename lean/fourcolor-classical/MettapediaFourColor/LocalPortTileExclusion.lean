import MettapediaFourColor.LocalPortTileOrient
import MettapediaFourColor.LocalPortRibbonRule
import MettapediaFourColor.LocalPortJointExclusion
import MettapediaFourColor.LocalPortArcRange

/-!
# A high vertex of degree at most thirteen

Select an inexpensive high vertex by Euler's identity. If the rim
has at least fourteen positions, its tiles supply either a matching
or one exceptional five between two sixes. The two repairs both
work from a complete colouring of a genuinely smaller planar map.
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
local instance tileRefEq (A : Type*) : DecidableEq A := Classical.typeDecidableEq A
local instance tileRefAdj {W : Type*} (H : SimpleGraph W) : DecidableRel H.Adj :=
  Classical.decRel _
attribute [-instance]
  GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype

local instance tileRefN {W : Type*} [Finite W] (H : SimpleGraph W) (v : W) :
    Fintype (H.neighborSet v) :=
  Fintype.ofFinite _

variable {B : Type} [Fintype B] [DecidableEq B] (A : Hypermap B)
  (small : A.MinimalCounterExample) (pt : B)

local instance tileRefF : Fintype (OrbitFace (original A small pt).toRotationSystem) :=
  Fintype.ofFinite _
open ReferenceCurvatureLocalization

theorem odd_limit {n m : ℕ} (d : (dualGraph A small pt).Dart)
    (deg : (dualGraph A small pt).degree d.fst = n + 5)
    (cheap : Budget.score (dualGraph A small pt) d.fst ≤ 2 * m + 1)
    (large : 7 ≤ n + 5) (room : 3 * m ≤ n + 6) (odd : m % 2 = 1) : False := by
  let G := dualGraph A small pt
  let R := rotation (original A small pt) (native A small pt)
  let geo := Native.geometry (original A small pt) (native A small pt)
  have high : 7 ≤ G.degree d.fst := deg ▸ (by omega : 7 ≤ n + 5)
  have need : Tile.Middle G d.fst := fun x f e => second_high A small pt f e
  obtain ⟨b,h⟩ := Tile.read geo d deg high need
  let p := Tile.degrees (n := n) R d
  let t := Tile.mark G (petal R d) (Fan.before geo d deg)
  have big : Tile.Tight p (fun i => Budget.fee G d.fst (petal R d i)) m :=
    ⟨room,h.le.trans cheap⟩
  by_cases once : ∀ i, Tile.mult p t i < 2
  · exact exclude A small pt d deg (Tile.pairs p t) (Tile.matched b big once)
      (Tile.disjoint b) (Tile.used b big once)
  push Not at once
  obtain ⟨i,hit⟩ := once
  obtain ⟨_,l,r⟩ := Tile.singleton b big i hit
  let e : G.Dart := ⟨(d.fst,petal R d i),EvenWheelBoundaryReading.petal_adjacent R d i⟩
  have next := Tile.orient geo e deg high need cheap room odd (Tile.neighbours geo d deg i 6 l r)
  let u := Tile.widths (Tile.degrees (n := n) R e)
  have wide : 4 ≤ ∑ j, u j := (Ribbon.starts next.toShape).2.2
  let _ : NeZero (∑ j, u j) := ⟨by omega⟩
  apply ribbon_rule A small pt (u := u) (k := ∑ j, u j) next e deg
  intro j
  exact (Nat.sub_add_cancel (le_trans (by decide : 4 ≤ 5)
    (geo.minimum_degree (petal R e (-j))))).symm

theorem long_rim {n : ℕ} (d : (dualGraph A small pt).Dart)
    (deg : (dualGraph A small pt).degree d.fst = n + 5)
    (cheap : Budget.score (dualGraph A small pt) d.fst ≤ 11)
    (big : 14 ≤ n + 5) : False :=
  odd_limit A small pt (m := 5) d deg cheap (by omega) (by omega) (by decide)

theorem thirteen :
    ∃ y ∈ high A small pt, (dualGraph A small pt).degree y ≤ 13 ∧
      Budget.score (dualGraph A small pt) y ≤ 11 := by
  let geo := Native.geometry (original A small pt) (native A small pt)
  obtain ⟨y,h,cheap⟩ := Budget.select_fee geo (fives_eq A small pt)
    (required A small pt) (fun v _ => reserve A small pt v)
  refine ⟨y,h,?_,cheap⟩
  by_contra! big
  let G := dualGraph A small pt
  have size : 14 ≤ G.degree y := big
  obtain ⟨v,e⟩ := (degree_pos_iff_exists_adj (G := G) (v := y)).mp (by omega)
  let d : G.Dart := ⟨(y,v),e⟩
  have deg : G.degree y = G.degree y - 5 + 5 := (Nat.sub_add_cancel (by omega)).symm
  exact long_rim A small pt d deg cheap (by omega)

end
end FourColor.Augment.Local.Port.Wheel
