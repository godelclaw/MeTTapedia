import MettapediaFourColor.StraightPoleMiddleGap

/-!
# The hexagon in a gap touches only one large vertex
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

include geo in
theorem gap_lone (cov : Covered G) (apart : ApartAt G v)
    (vp : G.Adj v p) (vy : G.Adj v y) (vq : G.Adj v q)
    (yp : G.Adj y p) (yq : G.Adj y q) (ne : p ≠ q)
    (dp : G.degree p = 5) (dy : G.degree y = 6) (dq : G.degree q = 5)
    (yr : G.Adj y r) (vr : v ≠ r) : G.degree r ≤ 6 := by
  obtain ⟨a,b,c,w,u,ya,yb,_,_,_,_,t,s,wa,ub,diff⟩ :=
    split_gap geo cov apart vp vy vq yp yq ne dp dy dq
  by_contra! high
  have z : PartnerOf G v r := ⟨vr,high,.cons vy (.cons yr .nil),by simp⟩
  have fix {i j} (partner : PartnerOf G v i)
      (edge : j = i ∨ G.Adj i j) (yj : G.Adj y j) : i = r := by
    refine apart _ _ partner z ?_
    rcases edge with rfl|e
    · exact ⟨.cons yj.symm (.cons yr .nil),by simp⟩
    exact ⟨.cons e (.cons yj.symm (.cons yr .nil)),by simp⟩
  exact diff ((fix t wa ya).trans (fix s ub yb).symm)

end
end FourColor.Augment.Local.Straight.Surround
