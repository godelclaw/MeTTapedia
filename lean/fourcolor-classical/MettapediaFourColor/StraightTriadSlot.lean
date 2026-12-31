import MettapediaFourColor.StraightTriadOuter
import MettapediaFourColor.StraightDemandTriangle

/-!
# A first choice that stays free against any one adjacent pentagon
-/
namespace FourColor.Augment.Local.Straight.Surround.Pay.Singles
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open ExceptionalCoreOrientation ExceptionalCoreCollision ExceptionalOverlap EvenWheelBoundaryReading
open Port.Height.Flood Port.Wheel.Parallel Port.Dual Port.Dual.Moment
open Port.Wheel.Parallel.Junction Plate Hinge.Branch Station
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
attribute [local instance] Classical.propDecidable
open Port.Wheel Parallel Ternary

variable {W : Type} [Finite W] {G : SimpleGraph W} [G.LocallyFinite] {R : Data G}
  (geo : WheelGeometricDomain.Data R) {p a b k x h e c f : W}

namespace Flower

/-- A direct choice compatible with any one adjacent pentagon's direct choice. -/
def Room (G : SimpleGraph W) [G.LocallyFinite] (p h : W) : Prop :=
  Offers G p h ∧ (8 ≤ G.degree h ∨
    ∀ q, G.Adj p q → G.degree q = 5 → ¬G.Adj q h)

def Fixed (G : SimpleGraph W) [G.LocallyFinite] (p : W) := ∃ h, Room G p h

def CornerSupply (G : SimpleGraph W) [G.LocallyFinite] :=
  ∀ ⦃p a b⦄, G.degree p = 5 → G.degree a = 5 → G.degree b = 5 →
    G.Adj p a → G.Adj p b → G.Adj a b → Fixed G p ∨ Fixed G a ∨ Fixed G b

omit [Finite W] in
theorem Room.space {q : W} (m : Room G p h) (e : G.Adj p q) (d : G.degree q = 5)
    (n : Offers G q k) : Space G h k := by
  by_cases same : h = k
  · subst k
    exact .inr (m.2.resolve_right (fun j => j q e d n.1))
  exact .inl same

include geo
theorem Cluster.tip (q : Cluster R p a b k x h e c f) (safe : PairChecks R)
    (large : 7 ≤ G.degree x) : Room G p x := by
  refine ⟨⟨q.first.spoke 3, large⟩, .inr ?_⟩
  intro u pu low ux
  obtain ⟨i, rfl⟩ := q.first.covers pu
  have two := (rim_adj geo q.first i 3).mp ux
  have sep : i = 2 ∨ i = 4 := by fin_cases i <;> first | decide | contradiction
  rcases sep with rfl | rfl
  · have m : 7 ≤ G.degree b := partners geo safe q.dp q.first 4 q.da low
    have := q.db
    omega
  have m : 7 ≤ G.degree a := partners geo safe q.dp q.first 3 low q.db
  have := q.da
  omega

theorem Cluster.side (q : Cluster R p a b k x h e c f) (safe : PairChecks R)
    (none : ¬ Fixed G p) {y : W} (offer : Offers G p y) :
    G.degree y = 7 ∧ (y = k ∨ y = h) := by
  have d : G.degree y = 7 := le_antisymm (by
    by_contra! more
    exact none ⟨_, offer, .inl more⟩) offer.2
  obtain ⟨i, rfl⟩ := q.first.covers offer.1
  refine ⟨d, ?_⟩
  have da := q.da
  have db := q.db
  have dx : G.degree x ≤ 6 := by
    by_contra! big
    exact none ⟨_, q.tip geo safe big⟩
  fin_cases i
  · change G.degree a = 7 at d
    omega
  · change G.degree b = 7 at d
    omega
  · exact .inl rfl
  · change G.degree x = 7 at d
    omega
  exact .inr rfl

omit geo [Finite W] in
private theorem occupied {u v w : W} (hu : G.degree u = 7) (hv : G.degree v = 7)
    (hw : G.degree w = 7) (ua : u = k ∨ u = h) (vb : v = h ∨ v = c)
    (wc : w = c ∨ w = k) (s : Space G u v) (t : Space G v w) (r : Space G w u) :
    G.degree k = 7 ∧ G.degree h = 7 ∧ G.degree c = 7 := by
  unfold Space at s t r
  grind

theorem Cluster.fixed (q : Cluster R p a b k x h e c f) (safe : PairChecks R)
    (closed : ClosedFree R) (chosen : Select G p a b) :
    Fixed G p ∨ Fixed G a ∨ Fixed G b := by
  by_contra! none
  obtain ⟨np, na, nb⟩ := none
  obtain ⟨u, v, w, pu, av, bw, s, t, r⟩ := chosen
  obtain ⟨du, l⟩ := q.side geo safe np pu
  obtain ⟨dv, m⟩ := q.rotate.side geo safe na av
  obtain ⟨dw, n⟩ := q.rotate.rotate.side geo safe nb bw
  obtain ⟨dk, dh, dc⟩ := occupied du dv dw l m n s t r
  refine q.corners geo closed dk dh dc ?_ ?_ ?_
  · by_contra! big
    exact np ⟨_, q.tip geo safe big⟩
  · by_contra! big
    exact na ⟨_, q.rotate.tip geo safe big⟩
  by_contra! big
  exact nb ⟨_, q.rotate.rotate.tip geo safe big⟩

theorem supply (safe : PairChecks R) (closed : ClosedFree R) (select : Selection G) :
    CornerSupply G := by
  intro p a b dp da db pa pb ab
  rcases geo.triangle_facial _ _ _ pa ab pb.symm with turn | turn
  · obtain ⟨_, _, _, _, _, _, q⟩ := cluster geo dp db da turn
    exact (q.fixed geo safe closed (select dp db da pb pa ab.symm)).imp_right Or.symm
  obtain ⟨_, _, _, _, _, _, q⟩ := cluster geo dp da db turn
  exact q.fixed geo safe closed (select dp da db pa pb ab)

end Flower
end
end FourColor.Augment.Local.Straight.Surround.Pay.Singles
