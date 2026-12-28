import MettapediaFourColor.StraightPoleBranchSide
import MettapediaFourColor.StraightPoleEndBill

/-!
# Moving an interior payment to a different rim
-/
namespace FourColor.Augment.Local.Straight.Surround
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open ExceptionalCoreOrientation ExceptionalOverlap EvenWheelBoundaryReading
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
variable {W : Type} {G : SimpleGraph W} [G.LocallyFinite] {R : Data G}
  {x y : W}

variable [Fintype W] (geo : WheelGeometricDomain.Data R) {v w p q r : W}

open Port.Height.Flood

attribute [local instance] Classical.propDecidable

variable {a b z t : W}

variable {c u : W}


open Port.Wheel Parallel Ternary

open Port.Dual.Moment Fin.NatCast

namespace Incidence

include geo

theorem next_pair (five : G.degree p = 5) (ea : G.Adj a p) (inside : interiorAt G a p)
    (diff : a ≠ b) (eb : G.Adj b p) (hb : 7 ≤ G.degree b) :
    ∃ x, G.Adj a x ∧ G.Adj b x ∧ G.Adj p x ∧ G.degree x = 5 := by
  obtain ⟨x,y,ne,ax,ay,px,py,dx,dy⟩ := inside
  rcases next_side geo five ea.symm px py eb.symm ax ay ne diff
      (by rintro rfl; omega) (by rintro rfl; omega) with e|e
  · exact ⟨_,ax,e.symm,px,dx⟩
  exact ⟨_,ay,e.symm,py,dy⟩

theorem long_pole (h : LastRules R) (high : 7 ≤ G.degree a) (ap : G.Adj a p)
    (ax : G.Adj a x) (five : G.degree p = 5) (dx : G.degree x = 5) (px : G.Adj p x) :
    ¬shortPole G a := by
  rintro ⟨small,lone⟩
  have two : 1 < (rim_fives G a).card := Finset.one_lt_card.mpr
    ⟨p,Finset.mem_filter.mpr ⟨(G.mem_neighborFinset _ _).mpr ap,five⟩,
      x,Finset.mem_filter.mpr ⟨(G.mem_neighborFinset _ _).mpr ax,dx⟩,px.ne⟩
  have := sparse_small geo h high small lone
  omega

variable (h : StripRules R)
include h

theorem relay (five : G.degree p = 5) (free : ¬buried G p) (ea : G.Adj a p)
    (high : 7 ≤ G.degree a) (inside : interiorAt G a p) :
    6 ≤ ∑ v ∈ LargeFaces G, endPay G p v := by
  obtain ⟨b,eb,hb,ab⟩ : ∃ b, G.Adj b p ∧ 7 ≤ G.degree b ∧ a ≠ b := by
    obtain ⟨x,y,ne,ax,ay,px,py,dx,dy⟩ := inside
    obtain ⟨v,w,vw,pv,hv,pw,hw⟩ := h.guard high ax ea ay px py ne dx (by omega) dy
    by_cases av : a = v
    · exact ⟨w,pw.symm,hw,av.symm ▸ vw⟩
    exact ⟨v,pv.symm,hv,av⟩
  have end_b : ¬interiorAt G b p := fun i => free ⟨_,_,ab,ea,eb,high,hb,inside,i⟩
  obtain ⟨x,_,bx,px,dx⟩ := next_pair geo five ea inside ab eb hb
  have m : b ∈ LargeFaces G := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hb⟩
  exact (pay_end eb end_b (.inl (long_pole geo h.toLastRules hb eb bx five dx px))).trans
    (Finset.single_le_sum (f := endPay G p) (fun _ _ => Nat.zero_le _) m)

end Incidence

end
end FourColor.Augment.Local.Straight.Surround
