import MettapediaFourColor.StraightPoleNineFloor
import MettapediaFourColor.StraightPoleTenFloor

/-!
# A consecutive pair or triple raises the minimum above the rim budget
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
theorem no_tight_pair (cov : Covered G) (guard : Protected G) (closed : NoOpen R) (e : G.Dart)
    (deg : G.degree e.fst = n + 5) (high : 7 ≤ G.degree e.fst) (cheap : saved G e.fst ≤ 36) :
    ¬ TightPair (n := n) (fun i => G.degree (petal R e (-i))) := by
  let z (i : Index n) := petal R e (-i)
  let f (i) := G.degree (z i)
  have near (i) : G.Adj e.fst (z i) := petal_adjacent R e _
  have edge (i) : G.Adj (z i) (z (i+1)) :=
    (petal_edge_iff R e geo.cyclic deg geo.triangular geo.triangle_facial _ _).mpr
      (.inr (by abel))
  have ctl : FloorControl f (fun i => save G (z i)) (saved G e.fst) :=
    floor_rim geo cov guard e deg high
  change ¬TightPair f
  rintro ⟨eq,i,hp,hy,hz,hq⟩
  have a := ctl.2 i
  have b := ctl.2 (i+1)
  simp only [eq,hp,hy,hz,hq] at a b
  rw [show floorPay 5 6 6 = 8 by decide] at a
  rw [show floorPay 6 6 5 = 8 by decide] at b
  have gain := pair_surplus geo cov closed high (near i) (near _) (near _) (near _)
    (edge _).symm (edge _) (edge _) hp hy hz hq
  omega

include geo in
theorem no_tight_triple (cov : Covered G) (guard : Protected G) (e : G.Dart)
    (deg : G.degree e.fst = n + 5) (high : 7 ≤ G.degree e.fst)
    (lone : ¬Touch G e.fst) (cheap : saved G e.fst ≤ 36) :
    ¬ TightTriple (n := n) (fun i => G.degree (petal R e (-i))) := by
  let z (i : Index n) := petal R e (-i)
  let f (i) := G.degree (z i)
  have near (i) : G.Adj e.fst (z i) := petal_adjacent R e _
  have edge (i) : G.Adj (z i) (z (i+1)) :=
    (petal_edge_iff R e geo.cyclic deg geo.triangular geo.triangle_facial _ _).mpr
      (.inr (by abel))
  have ctl : FloorControl f (fun i => save G (z i)) (saved G e.fst) :=
    floor_rim geo cov guard e deg high
  change ¬TightTriple f
  rintro ⟨eq,i,h₁,hp,hy,hq,h₂⟩
  have a := ctl.2 i
  have b := ctl.2 (i+1+1)
  simp only [h₁,hp,hy,hq,h₂] at a b
  rw [show floorPay 6 5 5 = 0 by decide] at a
  rw [show floorPay 5 5 6 = 0 by decide] at b
  have ne : z (i+1) ≠ z (i+1+1+1) := by
    have step := steps (i+1+1)
    rw [add_sub_cancel_right] at step
    exact fun h => step (neg_injective (petal_injective R e geo.cyclic deg h))
  have gain := triple_surplus geo guard high lone (near _) (near _) (near _) ne
    (edge _).symm (edge _) hp hy hq
  omega

end
end FourColor.Augment.Local.Straight.Surround
