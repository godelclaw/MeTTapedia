import MettapediaFourColor.StraightPoleLeafClear
import MettapediaFourColor.StraightPoleLeafRim

/-!
# Lower bound at every pentagon of the sphere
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

open EndCount

namespace LeafPay

include geo in
theorem credit_paid (h : Guards R) (dp : G.degree p = 5) :
    credit G p ≤ paid G p := by
  unfold credit
  split
  case isFalse => exact Nat.zero_le _
  next clean =>
    by_cases alone : Lone G p
    · have f := solo dp clean alone
      split <;> omega
    obtain ⟨x,px,dx,tri⟩ := pivot alone
    let d : G.Dart := ⟨(p,x),px⟩
    have num : G.degree d.fst = 0 + 5 := dp
    let w : Index 0 → W := places R d
    have s (i) : G.Adj p (w i) := petal_adjacent R d _
    have c (i) : G.Adj (w i) (w (i+1)) := places_adj geo d num i
    have n (i) : w i ≠ w (i+1+1) := places_ne geo d num i
    have total : paid G p = pay G p (w 1) + (pay G p (w 2) + (pay G p (w 3) +
        (pay G p (w 4) + pay G p (w 0)))) := by
      unfold paid
      rw [around_sum d num geo.cyclic (pay G p),Fin.sum_univ_succ,Fin.sum_univ_succ,
        Fin.sum_univ_succ,Fin.sum_univ_succ,Fin.sum_univ_one]
      rfl
    rw [total]
    split
    next t =>
      have few : (atFives G p).card ≤ 3 := by
        by_contra! e
        have := (branch_shape geo h dp (by omega)).1
        omega
      obtain ⟨z,pz,xz,dz⟩ := tri t
      have ez : z = w 4 ∨ z = w 1 :=
        two_facets geo px (s 4) (c 4).symm (s 1) (c 0) (n 4) pz xz
      rcases ez with rfl|rfl
      · have f := triangle_span geo dp clean few (s 0) (s 1) (s 2) (s 3) (s 4)
          (c 0) (c 1) (c 2) (c 3) (c 4) (n 0) (n 1) (n 2) (n 3) (n 4) dx dz
        omega
      have f := triangle_span geo dp clean few (s 1) (s 2) (s 3) (s 4) (s 0)
        (c 1) (c 2) (c 3) (c 4) (c 0) (n 1) (n 2) (n 3) (n 4) (n 0) dz dx
      omega
    next t =>
      have f := clear_span geo dp clean t (s 0) (s 1) (s 2) (s 3) (s 4)
        (c 0) (c 1) (c 2) (c 3) (c 4) (n 0) (n 3) dx
      omega

end LeafPay

end
end FourColor.Augment.Local.Straight.Surround
