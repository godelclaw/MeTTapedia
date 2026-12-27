import MettapediaFourColor.StraightPoleLimit

/-!
# Orient the pair of adjacent pentagons for the request schedule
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

include geo

theorem turn_pair (deg : G.degree v = 7) (pv : G.Adj v p) (qv : G.Adj v q)
    (pq : G.Adj p q) (dp : G.degree p = 5) (dq : G.degree q = 5) :
    ∃ d : G.Dart, d.fst = v ∧ G.degree d.snd = 5 ∧
      G.degree (petal R d (-1 : Index 2)) = 5 := by
  have orient {x y : W} (c : Corner R v x y) (dx : G.degree x = 5) (dy : G.degree y = 5) :
      ∃ d : G.Dart, d.fst = v ∧ G.degree d.snd = 5 ∧
        G.degree (petal R d (-1 : Index 2)) = 5 := by
    obtain ⟨a,b,t⟩ := c
    let l : G.Dart := ⟨(v,x),a⟩
    refine ⟨R.vertexRotation l,?_,?_,?_⟩
    · exact congrArg (fun e : G.Dart => e.fst) t
    · exact (congrArg (fun e : G.Dart => G.degree e.snd) t).trans dy
    change G.degree ((R.vertexRotation ^ 6) (R.vertexRotation l)).snd = 5
    rw [← Equiv.Perm.mul_apply,← pow_succ]
    have eq : G.degree l.fst = 6 + 1 := deg
    rw [← eq,FacialStarCompletion.pow_degree R geo.cyclic l]
    exact dx
  exact (geo.triangle_facial _ _ _ pv pq qv.symm).elim (fun c => orient c dp dq)
    (fun c => orient c dq dp)

end
end FourColor.Augment.Local.Straight.Surround
