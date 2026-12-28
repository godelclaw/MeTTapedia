import MettapediaFourColor.StraightPoleEndVotes

/-!
# Loss for a pentagon in a triangle or on a path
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

namespace EndCount
open scoped Classical
def Corner (G : SimpleGraph W) [G.LocallyFinite] (p : W) :=
  ∃ x ∈ atFives G p, ∃ y ∈ atFives G p, G.Adj x y

include geo in
theorem touches (d : G.Dart) (num : G.degree d.fst = 0+5) (corner : Corner G d.fst) :
    beside (mark d R) := by
  obtain ⟨x,mx,y,my,xy⟩ := corner
  obtain ⟨ax,sx⟩ := mem_atFives.mp mx
  obtain ⟨ay,sy⟩ := mem_atFives.mp my
  obtain ⟨i,rfl⟩ := WheelNeighborhood.covers R d geo.cyclic num ax
  obtain ⟨j,rfl⟩ := WheelNeighborhood.covers R d geo.cyclic num ay
  have hi (k : Index 0) (m : G.degree (petal R d k) = 5) : mark d R (-k) = true := by
    rw [mark,places,neg_neg,decide_eq_true_eq]; exact m
  rcases (petal_edge_iff R d geo.cyclic num geo.triangular geo.triangle_facial _ _).mp xy with q|q
  · exact ⟨-j,hi _ sy,by rw [show -j+1 = -i by rw [q]; abel]; exact hi _ sx⟩
  exact ⟨-i,hi _ sx,by rw [show -i+1 = -j by rw [q]; abel]; exact hi _ sy⟩

include geo in
theorem short (five : G.degree p = 5) :
    ((atFives G p).card = 0 → castVotes G p = 5) ∧
    ((atFives G p).card ≤ 1 → loss G p = 0) ∧
    ((atFives G p).card ≤ 2 → loss G p ≤ 2 ∧ (Corner G p → loss G p ≤ 1)) := by
  obtain ⟨x,e⟩ := (degree_pos_iff_exists_adj (G := G) (v := p)).mp (by omega)
  let d : G.Dart := ⟨(p,x),e⟩
  obtain ⟨m,s⟩ := read_marks geo d five
  have h := amounts (mark d R)
  rw [m,s] at h
  refine ⟨h.1,fun small => Nat.sub_eq_zero_of_le (h.2.1 small),fun few => ?_⟩
  obtain ⟨two,more⟩ := h.2.2 few
  change 2 ≤ castVotes G p at two
  unfold loss
  refine ⟨by omega, fun c => ?_⟩
  have : 3 ≤ castVotes G p := more (touches geo d five c)
  omega


end EndCount

end
end FourColor.Augment.Local.Straight.Surround
