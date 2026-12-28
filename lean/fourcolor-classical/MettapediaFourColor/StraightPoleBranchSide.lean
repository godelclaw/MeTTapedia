import MettapediaFourColor.StraightPoleBranchShape

/-!
# A continuation at the single tip crosses one of its two sides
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

open Port.Height.Flood

attribute [local instance] Classical.propDecidable

variable {a b z t : W}

variable {c u : W}


open Port.Wheel Parallel Ternary

include geo in
theorem next_side (dy : G.degree y = 5)
    (yp : G.Adj y p) (ya : G.Adj y a) (yb : G.Adj y b) (yt : G.Adj y t)
    (pa : G.Adj p a) (pb : G.Adj p b) (ab : a ≠ b)
    (pt : p ≠ t) (at' : a ≠ t) (bt : b ≠ t) : G.Adj a t ∨ G.Adj b t := by
  let d : G.Dart := ⟨(y,p),yp⟩
  have num : G.degree d.fst = 0 + 5 := dy
  have impl : ∀ (v w a' b' : W), G.Adj y v → G.Adj y w → G.Adj y a' → G.Adj y b' →
      G.Adj v w → G.Adj v a' → w ≠ a' → v ≠ b' → w ≠ b' → a' ≠ b' →
      G.Adj w b' ∨ G.Adj a' b' := by
    intro v w a' b' v0 w0 a0 b0 vw va wa vb wb ab'
    obtain ⟨i,rfl⟩ := WheelNeighborhood.covers R d geo.cyclic num v0
    obtain ⟨j,rfl⟩ := WheelNeighborhood.covers R d geo.cyclic num w0
    obtain ⟨k,rfl⟩ := WheelNeighborhood.covers R d geo.cyclic num a0
    obtain ⟨l,rfl⟩ := WheelNeighborhood.covers R d geo.cyclic num b0
    have read := petal_edge_iff R d geo.cyclic num geo.triangular geo.triangle_facial
    apply Or.imp ((read j l).mpr) ((read k l).mpr)
    exact step_five i j k l (fun e => wa (congrArg (petal R d) e))
      (fun e => vb (congrArg (petal R d) e)) (fun e => wb (congrArg (petal R d) e))
      (fun e => ab' (congrArg (petal R d) e)) ((read i j).mp vw) ((read i k).mp va)
  exact impl p a b t yp ya yb yt pa pb ab pt at' bt

end
end FourColor.Augment.Local.Straight.Surround
