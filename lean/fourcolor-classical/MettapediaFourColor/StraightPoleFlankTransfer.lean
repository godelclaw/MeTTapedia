import MettapediaFourColor.StraightPoleFlankPay

/-!
# The transfers to adjacent hexagons cancel around a large rim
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


variable {n : ℕ}

def flankSum (lone : Bool) (f : Index n → ℕ) :=
  ∑ i, flankPay lone (f i) (f (i+1)) (f (i+1+1))

include geo in
theorem flank_transfer (cov : Covered G) (guard : Protected G) (stop : NoCap G)
    (alone : ApartBare G) (closed : NoOpen R) (high : 7 ≤ G.degree a)
    (lone : Bool) (solo : lone = true → ¬Touch G a)
    (ap : G.Adj a p) (ay : G.Adj a y) (aq : G.Adj a q) (ne : p ≠ q)
    (yp : G.Adj y p) (yq : G.Adj y q) :
    flankPay lone (G.degree p) (G.degree y) (G.degree q) +
      grant G lone y p + grant G lone y q ≤
      save G y + grant G lone p y + grant G lone q y := by
  by_cases dy : G.degree y = 6
  · have out (t) : grant G lone y t = 0 := by simp [grant,dy]
    rw [out,out,add_zero,add_zero,flankPay,ite_eq_left dy]
    split
    · next yes =>
      rcases yes with dp|dq
      · have := flank_pay geo cov stop closed high lone ap ay aq ne yp yq dp dy
        omega
      have := flank_pay geo cov stop closed high lone aq ay ap ne.symm yq yp dq dy
      have h : (if lone = true ∨ G.degree p ≠ 6 ∧ G.degree q ≠ 6 then 10 else 9) =
          (if lone = true ∨ G.degree q ≠ 6 ∧ G.degree p ≠ 6 then 10 else 9) := by
        simp only [and_comm]
      rw [h]
      omega
    have := hex_eight alone dy
    omega
  have simple := floor_at geo cov guard high ap ay aq ne yp yq
  rw [flankPay,ite_eq_right dy]
  by_cases send : grant G lone y p ≠ 0 ∨ grant G lone y q ≠ 0
  · have data : lone = true ∧ G.degree y = 5 ∧ JointAt G y ∧
        (G.degree p = 6 ∨ G.degree q = 6) := by
      rcases send with left|right
      · unfold grant at left
        split at left
        · next h => exact ⟨h.1,h.2.1,h.2.2.1,.inl h.2.2.2⟩
        contradiction
      unfold grant at right
      split at right
      · next h => exact ⟨h.1,h.2.1,h.2.2.1,.inr h.2.2.2⟩
      contradiction
    obtain ⟨yes,five,t,one⟩ := data
    have lp : ¬7 ≤ G.degree p := fun d => solo yes ⟨p,ap,d⟩
    have lq : ¬7 ≤ G.degree q := fun d => solo yes ⟨q,aq,d⟩
    have both : ¬(G.degree p = 5 ∧ G.degree q = 5) := by omega
    have bound (t) : grant G lone y t ≤ 1 := by unfold grant; split <;> decide
    have b := (joint_loss t).trans loss_le_save
    simp only [floorPay,five,show ¬7 ≤ (5 : ℕ) by decide,lp,lq,both]
    simp
    have := bound p
    have := bound q
    omega
  push Not at send
  rw [send.1,send.2,add_zero,add_zero]
  omega

end
end FourColor.Augment.Local.Straight.Surround
