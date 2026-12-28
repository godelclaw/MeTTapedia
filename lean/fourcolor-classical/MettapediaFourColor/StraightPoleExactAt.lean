import MettapediaFourColor.StraightPoleSmallSave

/-!
# A large vertex saving forty cannot pay toward a bare pentagon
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


variable (h : Guards R)
include geo h

theorem cost_arc (high : 7 ≤ G.degree a) (ap : G.Adj a p) (ay : G.Adj a y)
    (aq : G.Adj a q) (ne : p ≠ q) (yp : G.Adj y p) (yq : G.Adj y q) :
    AroundCost (save G p) (save G y) (save G q) := by
  have l := flank_if_paid geo h high ap ay aq yp yq ne
  have r := flank_if_paid geo h high aq ay ap yq yp ne.symm
  refine ⟨rim_spectrum geo h high ay,?_,?_,?_⟩
  · intro zero
    by_contra! both
    have read (x) (small : save G x < 8) : G.degree x = 5 :=
      ((geo.minimum_degree _).eq_or_lt.resolve_right
        (fun k => small.not_ge (not_five_cost h k))).symm
    have m := h.guard high ap ay aq yp yq ne (read _ both.1)
      ((read y (by omega)).le.trans (by decide)) (read _ both.2)
    have u := (joint_loss m).trans loss_le_save
    omega
  · intro e
    have := l (.inl e)
    have := r (.inl e)
    omega
  intro e
  have := l (.inr e)
  have := r (.inr e)
  omega

theorem exact_at (high : 7 ≤ G.degree a) (bound : saved G a = 40)
    (ay : G.Adj a y) : 5 ∣ save G y := by
  let e : G.Dart := ⟨(a,y),ay⟩
  let n := G.degree a - 5
  have deg : G.degree e.fst = n + 5 := (Nat.sub_add_cancel (show 5 ≤ G.degree a by omega)).symm
  let z (i : Index n) := petal R e (-i)
  have near (i) : G.Adj a (z i) := petal_adjacent R e _
  have edge (i) : G.Adj (z i) (z (i+1)) :=
    (petal_edge_iff R e geo.cyclic deg geo.triangular geo.triangle_facial _ _).mpr
      (.inr (by abel))
  have ne (i) : z i ≠ z (i+1+1) := by
    have step := steps (i+1)
    rw [add_sub_cancel_right] at step
    exact fun h => step (neg_injective (petal_injective R e geo.cyclic deg h))
  have f : ExactRim (fun i => save G (z i)) := by
    refine ⟨by unfold n; omega,?_,fun i => cost_arc geo h high
      (near i) (near _) (near _) (ne i) (edge _).symm (edge _)⟩
    rw [← bound]
    change _ = saved G e.fst
    rw [saved,sum_petals (R := R) e deg geo.cyclic (save G)]
    exact Equiv.sum_comp (Equiv.neg _) (fun i : Index n => save G (petal R e i))
  have w := f.fives 0
  unfold z at w
  rw [neg_zero] at w
  exact w

end
end FourColor.Augment.Local.Straight.Surround
