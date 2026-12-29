import MettapediaFourColor.LocalPortSeamComp
import MettapediaFourColor.StraightBranchReadSplit
import MettapediaFourColor.StraightBranchReadNines
import MettapediaFourColor.StraightReadSeamSeven
import MettapediaFourColor.StraightReadSeamEight
import MettapediaFourColor.StraightReadSeamNine
import MettapediaFourColor.StraightReadSeamAcross
import MettapediaFourColor.StraightReadSeamSisters

/-!
# A usable chart or a heavy gap
-/
namespace FourColor.Augment.Local.Port.Dual.Moment.Pentads.Curvature.Seam
open SimpleGraph Mettapedia.GraphTheory.FourColor RimWord
open SimpleGraphDartRotation ExceptionalCoreOrientation ExceptionalCoreCollision
open ExceptionalOverlap EvenWheelBoundaryReading
open Fin.NatCast
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
attribute [local instance] Classical.propDecidable
attribute [-instance]
  GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype
variable {W : Type} {G : SimpleGraph W} {R : Data G}
  {s : Finset W} {h p q x y z u v a b c e f j : W}
  [Fintype W] [G.LocallyFinite] [DecidableEq W] (geo : WheelGeometricDomain.Data R)
  {d : ℕ} [NeZero d] {r : Fin d → W}


open Straight.Surround Straight.Surround.Hinge Straight.Surround.Hinge.Branch
open Straight.Surround.LeafPay Wheel.Parallel Wheel.Parallel.Junction Plate

/-- An embedded disk with a verified repair for the whole boundary. The hub
meets the marked component. No input colouring is part of the test. -/
def Tile (R : Data G) (s : Finset W) :=
  ∃ (P : Plate) (z : P.Label → W) (x : W),
    (spokesIn G s x).Nonempty ∧ P.Contract ∧ Chart P R z ∧
    (∃ j, z (P.base j) = x) ∧
    ∃ l, P.Covers l ∧ ∀ w, Proper w → Reaches (Pick.Fills l) w

/-- A seven with two pairs separated by a six. -/
def Split (R : Data G) (s : Finset W) :=
  ∃ (z : W) (r : Fin 7 → W), G.degree z = 7 ∧ RimAt R z r ∧
    G.degree (r 0) = 6 ∧ r 1 ∈ s ∧ r 2 ∈ s ∧ r 5 ∈ s ∧ r 6 ∈ s

/-- The gap argument uses the degree condition on both sides.
It is valid even when the marked set contains triangles. -/
structure Band (G : SimpleGraph W) [G.LocallyFinite] (s : Finset W) : Prop where
  five : ∀ ⦃p⦄, p ∈ s → G.degree p = 5
  border : ∀ ⦃p z⦄, p ∈ s → G.Adj p z → z ∉ s → 6 ≤ G.degree z

include geo
omit [Fintype W] [DecidableEq W] in
theorem wide_seven [Finite W] (k : Band G s) (split : ¬Split R s) (no : ¬Tile R s)
    {r : Fin 7 → W} (deg : G.degree z = 7) (o : RimAt R z r)
    (out : r 0 ∉ s) (m1 : r 1 ∈ s) (m2 : r 2 ∈ s) (m5 : r 5 ∈ s) (m6 : r 6 ∈ s)
    (b : Bump G (r 1) (r 0)) : Heavy G z (r 0) := by
  refine ⟨?_,fun a => by omega⟩
  have min := k.border m1 (o.edge geo.triangular 0).symm out
  by_contra ht
  rcases (show G.degree (r 0) = 6 ∨ G.degree (r 0) = 7 by omega) with x|x
  · exact split ⟨_,_,deg,o,x,m1,m2,m5,m6⟩
  obtain ⟨f,c,t⟩ := Axis.readSeamSeven geo deg (o.add 5) (k.five m5) (k.five m6)
    (k.five m1) (k.five m2) x b
  exact no ⟨_,_,_,⟨_,mem_spokesIn.mpr ⟨m1,o.spoke 1⟩⟩,SeamSeven.contract,c,⟨_,t⟩,
    _,SeamSeven.cover,SeamSeven.reach⟩

omit [Fintype W] [DecidableEq W] in
theorem wide_eight [Finite W] (k : Band G s) (no : ¬Tile R s)
    {r : Fin 8 → W} (deg : G.degree z = 8) (o : RimAt R z r)
    (out : r 0 ∉ s) (m1 : r 1 ∈ s) (m2 : r 2 ∈ s)
    (m : ∀ i, 4 ≤ i.val → r i ∈ s) (b : Bump G (r 1) (r 0)) : Heavy G z (r 0) := by
  have min := k.border m1 (o.edge geo.triangular 0).symm out
  have touch : (spokesIn G s z).Nonempty := ⟨_,mem_spokesIn.mpr ⟨m1,o.spoke 1⟩⟩
  constructor
  · by_contra ht
    rcases (show G.degree (r 0) = 6 ∨ G.degree (r 0) = 7 by omega) with x|x
    · obtain ⟨_,c,t⟩ := Axis.readSeamEight geo deg (o.add 4)
        (k.five (m 4 (by decide))) (k.five (m 5 (by decide)))
        (k.five (m 6 (by decide))) (k.five (m 7 (by decide)))
        (k.five m1) (k.five m2) x
      exact no ⟨_,_,_,touch,SeamEight.contract,c,⟨_,t⟩,_,SeamEight.cover,SeamEight.reach⟩
    obtain ⟨_,c,t⟩ := Wide.readDuo geo deg (o.add 4)
      (k.five (m 4 (by decide))) (k.five (m 5 (by decide)))
      (k.five (m 6 (by decide))) (k.five (m 7 (by decide)))
      (k.five m1) (k.five m2) ⟨x,b⟩
    exact no ⟨_,_,_,touch,Duo.contract,c,⟨_,t⟩,_,Duo.cover,Duo.reach⟩
  intro _ x tips
  have e : G.Adj (r 0) (r 7) := (o.edge geo.triangular 7).symm
  obtain ⟨_,c,t⟩ := Axis.readSeamSisters geo deg (o.add 4)
    (k.five (m 4 (by decide))) (k.five (m 5 (by decide)))
    (k.five (m 6 (by decide))) (k.five (m 7 (by decide)))
    (k.five m1) (k.five m2) x b (tips _ e (o.spoke 7))
  exact no ⟨_,_,_,touch,SeamSisters.contract,c,⟨_,t⟩,_,SeamSisters.cover,SeamSisters.reach⟩

omit [Fintype W] [DecidableEq W] in
theorem wide_nine [Finite W] (k : Band G s) (no : ¬Tile R s)
    {r : Fin 9 → W} (deg : G.degree z = 9) (o : RimAt R z r)
    (out : r 0 ∉ s) (m1 : r 1 ∈ s) (m2 : r 2 ∈ s)
    (m : ∀ i, 4 ≤ i.val → r i ∈ s) (b : Bump G (r 1) (r 0)) : Heavy G z (r 0) := by
  have min := k.border m1 (o.edge geo.triangular 0).symm out
  have touch : (spokesIn G s z).Nonempty := ⟨_,mem_spokesIn.mpr ⟨m1,o.spoke 1⟩⟩
  constructor
  · by_contra ht
    rcases (show G.degree (r 0) = 6 ∨ G.degree (r 0) = 7 by omega) with x|x
    · obtain ⟨_,c,t⟩ := Axis.readSeamNine geo deg (o.add 4)
        (k.five (m 4 (by decide))) (k.five (m 5 (by decide)))
        (k.five (m 6 (by decide))) (k.five (m 7 (by decide)))
        (k.five (m 8 (by decide)))
        (k.five m1) (k.five m2) x
      exact no ⟨_,_,_,touch,SeamNine.contract,c,⟨_,t⟩,_,SeamNine.cover,SeamNine.reach⟩
    obtain ⟨_,c,t⟩ := Wide.readLongPair geo deg (o.add 4)
      (k.five (m 4 (by decide))) (k.five (m 5 (by decide)))
      (k.five (m 6 (by decide))) (k.five (m 7 (by decide)))
      (k.five (m 8 (by decide)))
      (k.five m1) (k.five m2) ⟨x,b⟩
    exact no ⟨_,_,_,touch,LongPair.contract,c,⟨_,t⟩,_,LongPair.cover,LongPair.reach⟩
  intro _ x tips
  have e : G.Adj (r 0) (r 8) := (o.edge geo.triangular 8).symm
  obtain ⟨_,c,t⟩ := Axis.readSeamAcross geo deg (o.add 4)
    (k.five (m 4 (by decide))) (k.five (m 5 (by decide)))
    (k.five (m 6 (by decide))) (k.five (m 7 (by decide)))
    (k.five (m 8 (by decide)))
    (k.five m1) (k.five m2) x b (tips _ e (o.spoke 8))
  exact no ⟨_,_,_,touch,SeamAcross.contract,c,⟨_,t⟩,_,SeamAcross.cover,SeamAcross.reach⟩

omit [Fintype W] [DecidableEq W] in
theorem band_gaps [Finite W] (k : Band G s) (split : ¬Split R s) (no : ¬Tile R s) : Gaps R s :=
  ⟨wide_seven geo k split no, wide_eight geo k no, wide_nine geo k no⟩

omit [Fintype W] [DecidableEq W] in
theorem gaps [Finite W] (k : Strip G s) (split : ¬Split R s) (no : ¬Tile R s) : Gaps R s :=
  band_gaps geo ⟨k.five,k.border⟩ split no

/-- The four alternatives use only the incidence, degrees and rotation
of the graph. They are independent of any initial matching or field. -/
theorem supply (c : G.Preconnected) (balance : Euler G)
    (link : Together G s) (n : s.Nonempty) (k : Strip G s)
    (few : (remote G s).card < 6) :
    ¬Large G s ∨ ¬Shield G s ∨ Split R s ∨ Tile R s ∨ Tile (reflect R) s := by
  by_contra! h
  obtain ⟨tall,shield,split,a,b⟩ := h
  have inv : ¬Split (reflect R) s := by
    rintro ⟨z,r,deg,o,e,m1,m2,m5,m6⟩
    exact split ⟨z,_,deg,backRow o 0,e,m6,m5,m2,m1⟩
  have clean : Clear R s := ⟨gaps geo k split a,gaps (reflect_geo geo) k inv b⟩
  exact Nat.not_lt_of_ge (six_remote geo c balance link n k shield clean tall) few

end
end FourColor.Augment.Local.Port.Dual.Moment.Pentads.Curvature.Seam
