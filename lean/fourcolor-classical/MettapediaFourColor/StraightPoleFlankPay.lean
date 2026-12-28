import MettapediaFourColor.StraightPoleFlankNeedsTwo

/-!
# A pentagonal flank lets a hexagon retain nine or ten units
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

variable {c d u : W}


/-- Use the last unit from a shared pentagon only on a rim without large neighbours. -/
def grant (G : SimpleGraph W) [G.LocallyFinite] (lone : Bool) (x y : W) :=
  if lone = true ∧ G.degree x = 5 ∧ JointAt G x ∧ G.degree y = 6 then 1 else 0

def flankPay (lone : Bool) (p y q : ℕ) :=
  if y = 6 then
    if p = 5 ∨ q = 5 then
      if lone = true ∨ (p ≠ 6 ∧ q ≠ 6) then 10 else 9
    else 8
  else floorPay p y q

include geo
variable (cov : Covered G) (stop : NoCap G) (closed : NoOpen R) (high : 7 ≤ G.degree a)
include cov stop closed high

theorem flank_pay (lone : Bool)
    (ap : G.Adj a p) (ay : G.Adj a y) (aq : G.Adj a q) (ne : p ≠ q)
    (yp : G.Adj y p) (yq : G.Adj y q) (dp : G.degree p = 5) (dy : G.degree y = 6) :
    (if lone = true ∨ (G.degree p ≠ 6 ∧ G.degree q ≠ 6) then 10 else 9) ≤
      save G y + grant G lone p y := by
  by_cases emp : nearBare G y = ∅
  · have h : save G y = 10 := by simp [save,spend,required,emp,dy]
    rw [h]
    split <;> omega
  obtain ⟨b,hb⟩ := Finset.nonempty_iff_ne_empty.mpr emp
  obtain ⟨dq,sy,sp⟩ := flank_needs_two geo cov stop closed high ap ay aq yp yq ne dp dy hb
  have large : 9 ≤ save G y := by
    have := min_le_left (slot G y) (required G y)
    unfold save spend
    simp only [slot,dy,sy] at this ⊢
    norm_num at this ⊢
    omega
  simp [grant,dp,dy,sp,dq]
  split <;> omega

omit geo cov stop closed high in
theorem hex_eight (alone : ApartBare G) (dy : G.degree y = 6) : 8 ≤ save G y := by
  have one : (nearBare G y).card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro x h z m
    obtain ⟨hx,yx⟩ := near_iff.mp h
    obtain ⟨hz,yz⟩ := near_iff.mp m
    by_contra n
    exact alone ⟨hx,hz,n,_,yx.symm,yz.symm⟩
  have a : spend G y ≤ 2 * (nearBare G y).card := by
    refine le_trans (min_le_right _ (required G y)) ?_
    simp [required,dy]
  unfold save
  omega

end
end FourColor.Augment.Local.Straight.Surround
