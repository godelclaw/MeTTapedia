import MettapediaFourColor.StraightCoinGain
import MettapediaFourColor.StraightBranchWide

/-!
# A pentagon with one large neighbour fixes its outer rim
-/
namespace FourColor.Augment.Local.Straight.Surround.Pay
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open ExceptionalCoreOrientation ExceptionalCoreCollision ExceptionalOverlap EvenWheelBoundaryReading
open Port.Height.Flood Port.Wheel.Parallel Port.Dual Port.Dual.Moment
open Port.Wheel.Parallel.Junction Plate Hinge.Branch Station
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
attribute [local instance] Classical.propDecidable

variable {W : Type} [Fintype W] {G : SimpleGraph W} [G.LocallyFinite] {R : Data G}
  (geo : WheelGeometricDomain.Data R) {p a b c d h g x y z u v t q w e i j k l : W}

include geo

omit [Fintype W] in
theorem nextSix [Finite W] (size : G.degree p = 6)
    (left : Corner R h p a) (right : Corner R h d p) :
    ∃ b c t, RimAt R p ![h, a, b, c, t, d] := by
  obtain ⟨r, row, r0, r1⟩ := RimAt.start geo size (Corner.rotate _ geo.triangular left)
  have r5 : r 5 = d := by
    have e : Corner R p (r 0) (r 5) := row.order 5
    rw [r0] at e
    exact distinct_next R e (Corner.rotate _ geo.triangular (Corner.rotate _ geo.triangular right))
  have eq : r = ![h, a, r 2, r 3, r 4, d] := by
    funext j
    fin_cases j <;> first | rfl | assumption
  rw [eq] at row
  exact ⟨_, _, _, row⟩

omit [Fintype W] in
theorem ordered [Finite W] {n : ℕ} (d : G.Dart) (num : G.degree d.fst = n + 5) :
    RimAt R d.fst (places (n := n) R d) := by
  constructor
  · intro j k e
    exact neg_injective (WheelNeighborhood.neighbor_injective R d geo.cyclic num
      (by omega) e)
  · intro v adj
    obtain ⟨i,rfl⟩ := WheelNeighborhood.covers R d geo.cyclic num adj
    exact ⟨-i,by simp [places,petal]⟩
  intro i
  have t := hub_corner (n := n) R d geo.cyclic num (-(i+1))
  rw [neg_add,add_assoc,neg_add_cancel,add_zero] at t
  rwa [places,places,neg_add]

omit [Fintype W] in
theorem partners [Finite W] (safe : PairChecks R) {r : Fin 5 → W} (size : G.degree p = 5)
    (row : RimAt R p r) (j : Fin 5) (left : G.degree (r (j + 1)) = 5)
    (right : G.degree (r (j + 3)) = 5) : 7 ≤ G.degree (r (j + 2)) := by
  let d : G.Dart := ⟨(p,r 0),row.spoke 0⟩
  have eq : r = places (n := 0) R d := Junction.agree row (ordered geo d size) rfl
  rw [eq] at left right ⊢
  exact (tier_of (geo.minimum_degree _)).2.2.mp (PairChecks.across geo safe d size j
    ((tier_of (geo.minimum_degree _)).1.mpr left) ((tier_of (geo.minimum_degree _)).1.mpr right))

omit geo [Fintype W] in
theorem private_low (hp : station G p = soleFive) (large : 7 ≤ G.degree h)
    (row : RimAt R p ![h, a, b, c, d]) : G.degree b ≤ 6 ∧ G.degree c ≤ 6 := by
  obtain ⟨_,_,no⟩ := sole_iff.mp hp
  constructor
  · by_contra! high
    exact no ⟨h,b,row.dist.ne (by decide : (0 : Fin 5) ≠ 2),
      row.spoke 0,large,row.spoke 2,high⟩
  · by_contra! high
    exact no ⟨h,c,row.dist.ne (by decide : (0 : Fin 5) ≠ 3),
      row.spoke 0,large,row.spoke 3,high⟩

omit [Fintype W] in
theorem private_pair [Finite W] (safe : PairChecks R) (large : 7 ≤ G.degree h)
    (hp : station G p = soleFive) (hq : station G q = soleFive)
    (lp : RimAt R p ![h, a, b, c, q]) (rq : RimAt R q ![h, p, c, d, e]) :
    G.degree b = 6 ∧ G.degree d = 6 ∧ (G.degree c = 5 ∨ G.degree c = 6) := by
  obtain ⟨l,m⟩ := private_low hp large lp
  obtain ⟨_,r⟩ := private_low hq large rq
  have five := (sole_iff.mp hp).1
  have other := (sole_iff.mp hq).1
  have high : G.degree b = 5 → 7 ≤ G.degree c :=
    fun z => partners geo safe five lp 1 z other
  have more : G.degree d = 5 → 7 ≤ G.degree c :=
    fun z => partners geo safe other rq 0 five z
  have := geo.minimum_degree b
  have := geo.minimum_degree c
  have := geo.minimum_degree d
  omega

end
end FourColor.Augment.Local.Straight.Surround.Pay
