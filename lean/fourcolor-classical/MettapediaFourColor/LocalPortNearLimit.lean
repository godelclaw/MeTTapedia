import MettapediaFourColor.LocalPortElevenBreaks
import MettapediaFourColor.LocalPortTilePeriodic
import MettapediaFourColor.LocalPortShareSupply

/-!
# Near equality in the rim bound

Every high hub with score at most 2m + 1 and at least 3m − 1
neighbours forces a particular cyclic word. An exact tiling
would give a nonempty matching. With one overlap, odd m gives
an even rim, and m = 4 gives the eleven-wheel. The only possible
exceptions have even m at least six.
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
local instance limitRefEq (A : Type*) : DecidableEq A := Classical.typeDecidableEq A
local instance limitRefAdj {W : Type*} (H : SimpleGraph W) : DecidableRel H.Adj :=
  Classical.decRel _
attribute [-instance]
  GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype

local instance limitRefN {W : Type*} [Finite W] (H : SimpleGraph W) (v : W) :
    Fintype (H.neighborSet v) :=
  Fintype.ofFinite _

variable {B : Type} [Fintype B] [DecidableEq B] (A : Hypermap B)
  (small : A.MinimalCounterExample) (pt : B)

local instance limitRefF : Fintype (OrbitFace (original A small pt).toRotationSystem) :=
  Fintype.ofFinite _

local notation "G" => dualGraph A small pt

local notation "R" => rotation (original A small pt) (native A small pt)
open FourColor.Augment.Local.Port.Dual CurvatureSixStarSupply


open Ribbon.Eleven

theorem eleven_rule (d : (G).Dart) (deg : (G).degree d.fst = 11)
    (hits : Tile.Shows (Tile.degrees (n := 6) R d) Tile.period) : False := by
  obtain ⟨e,size,reading⟩ := read_shift A small pt d (n := 6) deg hits
  have eq : ∀ i : Index 6, Tile.period i = width i := by decide +kernel
  have ordered := Row.ordered shape.fits
  rw [Ribbon.Eleven.read] at ordered
  exact spaced_rule A small pt shell ordered (Ribbon.spaced (by decide : 4 ≤ 15) shape.odd)
    solve e size fun i => (reading i).trans (congrArg (· + 4) (eq i))

theorem near_limit {n m : ℕ} (d : (G).Dart) (deg : (G).degree d.fst = n + 5)
    (high : 7 ≤ n + 5) (room : 3 * m ≤ n + 6) (cheap : Budget.score G d.fst ≤ 2 * m + 1) :
    6 ≤ m ∧ m % 2 = 0 ∧ n + 6 = 3 * m ∧
      Tile.Shows (Tile.degrees (n := n) R d) Tile.period := by
  have even : m % 2 = 0 := by
    by_contra h
    exact odd_limit A small pt d deg cheap high room (by omega)
  have geo := Native.geometry (original A small pt) (native A small pt)
  have need : Tile.Middle G d.fst := fun x f e => second_high A small pt f e
  obtain ⟨b,h⟩ := Tile.read geo d deg (deg.symm ▸ high) need
  let p := Tile.degrees (n := n) R d
  let t := Tile.mark G (petal R d) (Fan.before geo d deg)
  have big : Tile.Tight p (fun i => Budget.fee G d.fst (petal R d i)) m :=
    ⟨room,h.le.trans cheap⟩
  by_cases once : ∀ i, Tile.mult p t i < 2
  · exact False.elim (exclude A small pt d deg (Tile.pairs p t) (Tile.matched b big once)
      (Tile.disjoint b) (Tile.used b big once))
  push Not at once
  obtain ⟨i,hit⟩ := once
  have len := (Tile.overlap b big i hit).1
  have shows := Tile.periodic b big i hit
  refine ⟨?_,even,len,shows⟩
  by_contra short
  obtain rfl : n = 6 := by omega
  exact eleven_rule A small pt d deg shows

theorem length_score (x : Face (original A small pt)) (hi : 7 ≤ (G).degree x) :
    (G).degree x + 2 ≤ 3 * (Budget.score G x / 2) ∨
    (17 ≤ (G).degree x ∧ (G).degree x % 6 = 5 ∧
      (G).degree x + 1 = 3 * (Budget.score G x / 2)) := by
  refine or_iff_not_imp_left.mpr fun h => ?_
  obtain ⟨v,e⟩ := (degree_pos_iff_exists_adj G x).mp (by omega : 0 < (G).degree x)
  let d : (G).Dart := ⟨(x,v),e⟩
  have deg : (G).degree d.fst = (G).degree x - 5 + 5 :=
    (Nat.sub_add_cancel (by omega : 5 ≤ (G).degree x)).symm
  obtain ⟨size,even,len,_⟩ := near_limit A small pt (m := Budget.score G x / 2)
    d deg (by omega) (by omega) (by change Budget.score G x ≤ _; omega)
  omega

theorem low_score_short (x : Face (original A small pt)) (hi : 7 ≤ (G).degree x)
    (cheap : Budget.score G x ≤ 9) : (G).degree x ≤ 10 := by
  have := length_score A small pt x hi
  omega

end
end FourColor.Augment.Local.Port.Wheel
