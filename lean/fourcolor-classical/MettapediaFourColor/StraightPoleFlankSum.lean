import MettapediaFourColor.StraightPoleFlankTransfer

/-!
# Summing the stronger flank estimate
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

include geo in
theorem flank_rim (cov : Covered G) (guard : Protected G) (stop : NoCap G)
    (alone : ApartBare G) (closed : NoOpen R) (e : G.Dart)
    (deg : G.degree e.fst = n + 5) (high : 7 ≤ G.degree e.fst)
    (lone : Bool) (solo : lone = true → ¬Touch G e.fst) :
    flankSum (n := n) lone (fun i => G.degree (petal R e (-i))) ≤ saved G e.fst := by
  let z (i : Index n) := petal R e (-i)
  have read : saved G e.fst = ∑ i, save G (z (i+1)) := by
    rw [saved,sum_petals (R := R) e deg geo.cyclic (save G)]
    exact (Equiv.sum_comp ((Equiv.addRight (1 : Index n)).trans (Equiv.neg _))
      (fun i => save G (petal R e i))).symm
  have near (i) : G.Adj e.fst (z i) := petal_adjacent R e _
  have edge (i) : G.Adj (z i) (z (i+1)) :=
    (petal_edge_iff R e geo.cyclic deg geo.triangular geo.triangle_facial _ _).mpr
      (.inr (by abel))
  have ne (i) : z i ≠ z (i+1+1) := by
    have step := steps (i+1)
    rw [add_sub_cancel_right] at step
    exact fun h => step (neg_injective (petal_injective R e geo.cyclic deg h))
  have b := Finset.sum_le_sum (s := Finset.univ) fun i _ =>
    flank_transfer geo cov guard stop alone closed high lone solo
      (near i) (near _) (near _) (ne i) (edge _).symm (edge _)
  have rot (u : Index n → ℕ) : (∑ i, u (i + 1)) = ∑ i, u i :=
    Equiv.sum_comp (Equiv.addRight (1 : Index n)) u
  simp only [Finset.sum_add_distrib,
    rot (fun i => grant G lone (z i) (z (i+1))),
    rot (fun i => grant G lone (z (i+1)) (z i))] at b
  rw [read]
  change (∑ i, flankPay lone (G.degree (z i)) (G.degree (z (i+1))) (G.degree (z (i+1+1)))) ≤ _
  omega

end
end FourColor.Augment.Local.Straight.Surround
