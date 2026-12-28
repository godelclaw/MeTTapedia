import MettapediaFourColor.StraightPoleGapLone

/-!
# Orient an exposed wheel without reading the exposed degree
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

open Port.Wheel
include geo in
theorem orient_gap {n : ℕ} (vp : G.Adj v p) (vy : G.Adj v y) (vq : G.Adj v q)
    (yp : G.Adj y p) (yq : G.Adj y q) (ne : p ≠ q)
    (dp : G.degree p = 5) (dy : G.degree y = n + 5) (dq : G.degree q = 5)
    (low : ∀ r, G.Adj y r → v ≠ r → G.degree r ≤ 6) :
    ∃ e : G.Dart, e.fst = y ∧ petal R e (-Arc.last n) = v ∧
      ∀ i : Index n, i ≠ Arc.last n →
        G.degree (petal R e (-i)) = 5 ∨
          i ≠ 0 ∧ i ≠ Arc.pen n ∧ G.degree (petal R e (-i)) = 6 := by
  let t : G.Dart := ⟨(y,v),vy.symm⟩
  let e := R.vertexRotation.symm t
  have eq : R.vertexRotation e = t := Equiv.apply_symm_apply _ _
  have fst : e.fst = y := (R.vertexRotation_fst e).symm.trans (congrArg (·.fst) eq)
  have last : petal R e (-Arc.last n) = v := by
    rw [Arc.neg_last]
    change ((R.vertexRotation ^ (1 : ℕ)) e).snd = v
    rw [pow_one,eq]
  have deg : G.degree e.fst = n + 5 := by rw [fst,dy]
  have cycle := petal_edge_iff R e geo.cyclic (n := n) deg geo.triangular geo.triangle_facial
  refine ⟨e,fst,last,?_⟩
  intro i hi
  have adj : G.Adj y (petal R e (-i)) := by rw [← fst]; exact petal_adjacent _ _ _
  have flank (h : i = 0 ∨ i = Arc.pen n) : G.degree (petal R e (-i)) = 5 := by
    have link : G.Adj v (petal R e (-i)) := by
      rw [← last,cycle]
      rcases h with rfl|rfl
      · exact .inr (by rw [neg_zero,zero_add,Arc.neg_last])
      · left
        rw [← Arc.pen_step]
        abel
    by_cases ep : petal R e (-i) = p
    · rwa [ep]
    have eq := Port.Height.Flood.sides geo vy vp yp link adj vq yq ep ne.symm
    rwa [eq]
  by_cases a : i = 0
  · exact .inl (flank (.inl a))
  by_cases b : i = Arc.pen n
  · exact .inl (flank (.inr b))
  have bound := low _ adj (fun h => hi (neg_injective (petal_injective R e geo.cyclic
    (n := n) deg (h.symm.trans last.symm))))
  have m := geo.minimum_degree (petal R e (-i))
  exact or_iff_not_imp_left.mpr fun _ => ⟨a,b,by omega⟩

end
end FourColor.Augment.Local.Straight.Surround
