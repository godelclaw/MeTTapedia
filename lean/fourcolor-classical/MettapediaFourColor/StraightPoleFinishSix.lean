import MettapediaFourColor.StraightPoleFifthPlace

/-!
# Complete the remaining three turns of a hexagon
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

open Port.Wheel.Parallel.Wings
variable {a b c f : W}
include geo

theorem finish_six (d : G.degree v = 6)
    (ab : Corner R v a b) (bc : Corner R v b c) (cf : Corner R v c f) :
    ∃ s t, Corner R v f s ∧ Corner R v s t ∧ Corner R v t a := by
  let k : G.Dart := ⟨(v,a),ab.1⟩
  let u : Fin 6 → W := WheelNeighborhood.neighbor R k
  have link (i : Fin 6) : Corner R v (u i) (u (i+1)) :=
    WheelNeighborhood.corner R k geo.cyclic d (by decide) i
  have one : u 1 = b := distinct_next R (link 0) ab
  have two : u 2 = c := distinct_next R (one ▸ link 1 : Corner R v b (u 2)) bc
  have three : u 3 = f := distinct_next R (two ▸ link 2 : Corner R v c (u 3)) cf
  exact ⟨u 4,u 5,three ▸ link 3,link 4,link 5⟩

end
end FourColor.Augment.Local.Straight.Surround
