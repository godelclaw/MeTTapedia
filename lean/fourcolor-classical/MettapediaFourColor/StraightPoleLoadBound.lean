import MettapediaFourColor.StraightPoleRemaining
import MettapediaFourColor.StraightPoleFee
import MettapediaFourColor.StraightPoleHotCover

/-!
# Only an isolated large vertex of degree eight to fifteen can owe a positive amount
-/
namespace FourColor.Augment.Local.Straight.Surround
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open ExceptionalCoreOrientation ExceptionalOverlap EvenWheelBoundaryReading
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
variable {W : Type} {G : SimpleGraph W} [G.LocallyFinite] {R : Data G}
  {x y : W}

variable [Finite W] (geo : WheelGeometricDomain.Data R) {v w p q r : W}

include geo in
theorem load_bound (cov : Covered G) (thin : Sparse G) (apart : ApartAt G v)
    (high : 7 ≤ G.degree v)
    (lone : G.degree v < (rim_fives G v).card + 6 → ¬Touch G v)
    (skip : ¬Seven G v) (bad : ∀ x, ¬FitsRim R x) :
    (rim_fives G v).card + 6 ≤ G.degree v + loadAt G v := by
  by_cases small : (rim_fives G v).card + 6 ≤ G.degree v
  · omega
  have off := lone (lt_of_not_ge small)
  have no := apart_no_fan geo cov thin high apart
  have cap := third_bound geo high no
  have gap : OneHex G v := by
    by_contra miss
    have low {x} (e : G.Adj v x) : G.degree x ≤ 6 := le_of_not_gt fun t => off ⟨_,e,t⟩
    have h := low_profile geo low
      (fun a b c d e i j k l => miss ⟨_,_,_,a,b,c,d,e,i,j,k,l⟩) no high skip
    exact bad v (fit_hot geo (h.2 (by omega)))
  have wide : 8 ≤ G.degree v := by
    by_contra short
    obtain ⟨p,y,q,vp,vy,vq,yp,yq,ne,dp,dy,dq⟩ := gap
    exact bad y (fit_gap geo cov apart (by omega) vp vy vq yp yq ne dp dy dq)
  have bill : Unpaid G v := ⟨wide,by omega,off,gap⟩
  simp only [loadAt,bill,↓reduceIte]
  unfold capacity
  omega

end
end FourColor.Augment.Local.Straight.Surround
