import MettapediaFourColor.StraightPoleFinishSix
import MettapediaFourColor.StraightPoleOpenWings

/-!
# The two independently exposed hexagons on each side share the same seam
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
set_option maxHeartbeats 900000 in
include geo in
theorem MiddleStar.chart {u : Fin 7 → W} {b s t : W}
    (m : MiddleStar R v w u x b s t) :
    ∃ z, Chart R z ∧ ∀ k : G.Walk (z 9) (z 14), 4 ≤ k.length := by
  have rot {i j k} (h : Corner R i j k) := Corner.rotate R geo.triangular h
  have a := m.row
  have h := a.turn
  have lp := rot (h 5)
  have la := rot (rot (h 4))
  have ls := rot (rot m.left.2)
  have sp := rot m.left.2
  have sx := rot (rot m.left.1)
  have sb := rot (rot m.outer.2)
  obtain ⟨d,e,ld,le,lf⟩ := finish_six geo a.left.2 lp la ls
  obtain ⟨i,d',si,sd,sf⟩ := finish_six geo m.degree.2.1 sp sx sb
  have same := turn_back geo sf (rot ld)
  subst d'
  have rq := rot m.right.1
  have ra := rot (h 2)
  have rb := rot (rot (h 1))
  have tx := rot m.outer.1
  have tq := rot m.right.2
  have tr := rot (rot m.right.1)
  obtain ⟨f,g,rf,rg,rt⟩ := finish_six geo a.right.2 rq ra rb
  obtain ⟨g',j,tg,tj,tb⟩ := finish_six geo m.degree.2.2 tx tq tr
  have same := distinct_next R tg (rot (rot rt))
  subst g'
  let z : Label → W :=
    ![u 4,u 3,v,x,u 5,s,u 2,t,u 1,u 0,u 6,e,d,i,b,j,g,f]
  have far : ∀ k : G.Walk (u 0) b, 4 ≤ k.length := by rw [a.zero]; exact m.far
  refine ⟨z,⟨?_,?_⟩,far⟩
  · intro c
    fin_cases c
    · exact a.pair.2
    · exact a.pair.1
    · exact a.size
    · exact m.degree.1
    · exact a.left.2
    · exact m.degree.2.1
    · exact a.right.2
    · exact m.degree.2.2
  intro c
  fin_cases c <;> intro k <;> fin_cases k
  · exact rot (rot (h 3))
  · exact rot m.join
  · exact m.left.1
  · exact m.left.2
  · exact rot (h 4)
  · exact rot (rot (h 2))
  · exact m.right.1
  · exact m.right.2
  · exact rot (rot m.join)
  · exact rot (h 3)
  · exact h 0
  · exact h 1
  · exact h 2
  · exact h 3
  · exact h 4
  · exact h 5
  · exact h 6
  · exact m.join
  · exact rot (rot m.right.2)
  · exact m.outer.1
  · exact m.outer.2
  · exact rot m.left.1
  · exact la
  · exact ls
  · exact ld
  · exact le
  · exact lf
  · exact lp
  · exact sx
  · exact sb
  · exact si
  · exact sd
  · exact sf
  · exact sp
  · exact rb
  · exact rf
  · exact rg
  · exact rt
  · exact rq
  · exact ra
  · exact tr
  · exact tg
  · exact tj
  · exact tb
  · exact tx
  · exact tq

end
end FourColor.Augment.Local.Straight.Surround
