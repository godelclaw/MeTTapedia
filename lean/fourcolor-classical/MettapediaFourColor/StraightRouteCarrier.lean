import MettapediaFourColor.StraightRouteArc
import MettapediaFourColor.StraightPoleLargeSides

/-!
# A short arc to a six adjacent to the bare pentagon

If the first carrier shares a rim edge with the direct pentagon,
the other triangle on the carrier spoke gives a second carrier.
The two pentagons are opposite on the first carrier's six-cycle.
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
open Port.Wheel Parallel Ternary Surround.Incidence

variable {W : Type} [Fintype W] {G : SimpleGraph W} [G.LocallyFinite] {R : Data G}
  (geo : WheelGeometricDomain.Data R) {p a b k x h e c f : W}
  {S T U : Finset W}

def Carrier (G : SimpleGraph W) [G.LocallyFinite] (h a b : W) :=
  ∃ x, ShortArc G h a x ∧ G.Adj x b ∧ G.degree x = 6

include geo in
theorem turn_carrier (rules : LastRules R) (high : 7 ≤ G.degree h)
    (bare : BareFive G b) (da : G.degree a = 5)
    (ha : G.Adj h a) (hx : G.Adj h x) (xb : G.Adj x b) (ax : G.Adj a x) :
    Carrier G h a b := by
  obtain ⟨p,q,hp,hq,xp,xq,pq,_⟩ := large_sides geo high hx
  have other : ∃ t, G.Adj h t ∧ G.Adj x t ∧ a ≠ t := by
    by_cases c : a = p
    · exact ⟨q,hq,xq,c.symm ▸ pq⟩
    exact ⟨p,hp,xp,c⟩
  obtain ⟨t,ht,xt,ne⟩ := other
  have off : ¬G.Adj a t := fun y => no_four geo da ha.symm ax hx y ht xt
  have ba : b ≠ a := by rintro rfl; exact bare.2 ⟨_,ha.symm,high⟩
  have tb : t ≠ b := by rintro rfl; exact bare.2 ⟨_,ht.symm,high⟩
  have dx := bare_hex geo rules.cov bare.1 bare.2 xb.symm
  have bt := (opposite_tips geo rules.cov rules.stop dx bare da ba xb ax.symm xt tb
    ne.symm).resolve_right off
  exact ⟨t,⟨ha,ht,ne,off,.inl ⟨x,hx,ax,xt⟩⟩,bt.symm,
    bare_hex geo rules.cov bare.1 bare.2 bt⟩

namespace Window
variable {n : ℕ} {d : G.Dart} (num : G.degree d.fst = n + 5)
local notation "z" => (petal R d : Index n → W)
include geo num

omit [Fintype W] in
theorem spoke_count [Finite W] (S : Finset W) :
    (Finset.univ.filter fun i => z i ∈ S).card = (spokeSet G S d.fst).card := by
  let c (v : W) : ℕ := if v ∈ S then 1 else 0
  have eq := sum_petals d num geo.cyclic c
  simp only [c,Finset.sum_boole,Nat.cast_id] at eq
  rw [← eq]
  apply congrArg Finset.card
  ext p
  simp only [Finset.mem_filter,SimpleGraph.mem_neighborFinset,spokeSet]
  exact ⟨fun h => ⟨h.2,h.1.symm⟩,fun h => ⟨h.2.symm,h.1⟩⟩

end Window

include geo in
theorem find_carrier (rules : LastRules R) (high : 7 ≤ G.degree h)
    (test : Tested G S) (bare : BareFive G b) (route : Via G b h)
    (dense : G.degree h ≤ (spokeSet G S h).card + 6) :
    ∃ a ∈ S, Carrier G h a b := by
  obtain ⟨x,hx,xb⟩ := route
  let d : G.Dart := ⟨(h,x),hx⟩
  let n := G.degree h - 5
  have num : G.degree d.fst = n + 5 := (Nat.sub_add_cancel (by omega : 5 ≤ G.degree h)).symm
  let z := (petal R d : Index n → W)
  have size : 7 ≤ n + 5 := num ▸ high
  have dx := bare_hex geo rules.cov bare.1 bare.2 xb.symm
  have off : z 0 ∉ S := by
    intro m
    have low : G.degree x = 5 := test _ m
    omega
  have bound : n + 5 ≤ (Finset.univ.filter fun i => z i ∈ S).card + 6 := by
    rw [Window.spoke_count geo num,← num]
    exact dense
  obtain ⟨i,mp,near⟩ := Window.nearby _ size off bound
  refine ⟨z i,mp,?_⟩
  rcases Window.around geo num near with short|arc
  · exact turn_carrier geo rules high bare (test (z i) mp) (petal_adjacent R d i) hx xb short
  exact ⟨x,arc,xb,dx⟩

end
end FourColor.Augment.Local.Straight.Surround.Pay.Singles
