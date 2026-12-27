import MettapediaFourColor.StraightPoleCornerFive
import MettapediaFourColor.StraightPoleApartFan

/-!
# Four hexagons around the neighbouring large vertex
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

variable (cov : Covered G) (apart : ApartAt G v) (vw : G.Adj v w)
    (large : 7 ≤ G.degree w)
include geo cov apart vw large

theorem no_second_five (vp : G.Adj v p) (vy : G.Adj v y)
    (py : G.Adj p y) (wy : G.Adj w y) (dp : G.degree p = 5) : False := by
  obtain ⟨a,pa,ya⟩ := outer_edge geo dp vp py vy
  obtain ⟨u,t,h⟩ := outer_light vp dp pa cov
  have wu := same_shadow apart (x := y) ⟨vw.ne,large,.cons vw .nil,by simp⟩ t
    (.inr wy) h (.inr ya.1)
  subst u
  have s := shadow_extend geo apart cov vp dp pa t h
  exact behind_next geo s.behind vp vy py dp (no_corner_five geo cov vw large apart vp dp) wy

omit geo cov [Finite W] in
theorem lone_large (vp : G.Adj v p) (ne : w ≠ p) : G.degree p ≤ 6 := by
  by_contra! high
  exact ne (apart _ _ ⟨vw.ne,large,.cons vw .nil,by simp⟩
    ⟨vp.ne,high,.cons vp .nil,by simp⟩ ⟨.cons vw.symm (.cons vp .nil),by simp⟩)

theorem two_six (vp : G.Adj v p) (vy : G.Adj v y)
    (py : G.Adj p y) (wy : G.Adj w y) (wp : w ≠ p) :
    G.degree y = 6 ∧ G.degree p = 6 := by
  have ny : G.degree y ≠ 5 := fun d => no_corner_five geo cov vw large apart vy d wy
  have np : G.degree p ≠ 5 := no_second_five geo cov apart vw large vp vy py wy
  have hiY := lone_large apart vw large vy wy.ne
  have hiP := lone_large apart vw large vp wp
  have loY := geo.minimum_degree y
  have loP := geo.minimum_degree p
  omega

end
end FourColor.Augment.Local.Straight.Surround
