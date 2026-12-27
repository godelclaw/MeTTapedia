import MettapediaFourColor.LocalPortMomentDistinct

/-!
# Gluing the two hexagons and their common pentagons
-/
namespace FourColor.Augment.Local.Port.Dual.Moment
open SimpleGraph Mettapedia.GraphTheory.FourColor RimWord
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096

namespace Diamond

open SimpleGraphDartRotation ExceptionalCoreOrientation ExceptionalCoreCollision
open ExceptionalOverlap Fin.NatCast
variable {W : Type} {G : SimpleGraph W} {R : Data G}
  {x y h t : W} {b : Fin 8 → W} {p q : W → Ink}

abbrev hubs (x t y : W) (b : Fin 8 → W) := ![x,t,y,b 3,b 4,b 5]
abbrev across (y h x : W) (b : Fin 8 → W) := ![y,h,x,b 7,b 0,b 1]
abbrev leftRow (t h : W) (b : Fin 8 → W) := ![t,h,b 5,b 6,b 7]
abbrev rightRow (h t : W) (b : Fin 8 → W) := ![h,t,b 1,b 2,b 3]

structure Rows (R : Data G) (x t y h : W) (b : Fin 8 → W) : Prop where
  top : RimAt R h (hubs x t y b)
  bottom : RimAt R t (across y h x b)
  left : RimAt R x (leftRow t h b)
  right : RimAt R y (rightRow h t b)

theorem glue [Finite W] [G.LocallyFinite] (geo : WheelGeometricDomain.Data R)
    {r : Fin 6 → W} (c : RimAt R h r) (sx : G.degree (r 0) = 5)
    (st : G.degree (r 1) = 6) (sy : G.degree (r 2) = 5) :
    ∃ b, Rows R (r 0) (r 1) (r 2) h b ∧ hubs (r 0) (r 1) (r 2) b = r := by
  have a : Corner R h (r 1) (r 0) := c.order 0
  have e : Corner R h (r 2) (r 1) := c.order 1
  have tx := Corner.rotate R geo.triangular a
  have yt := Corner.rotate R geo.triangular e
  obtain ⟨l,u,l0,l1⟩ := RimAt.start geo sx (Corner.rotate R geo.triangular tx)
  obtain ⟨m,v,m0,m1⟩ := RimAt.start geo st (Corner.rotate R geo.triangular yt)
  obtain ⟨n,w,n0,n1⟩ := RimAt.start geo sy yt
  have m2 : m 2 = r 0 := by
    have d : Corner R (r 1) (m 2) (m 1) := v.order 1
    rw [m1] at d
    exact corner_left_unique d tx
  have l2 : l 2 = r 5 := by
    have d : Corner R (r 0) (l 2) (l 1) := u.order 1
    have f : Corner R h (r 0) (r 5) := c.order 5
    rw [l1] at d
    exact corner_left_unique d (Corner.rotate R geo.triangular f)
  have l4 : l 4 = m 3 := by
    have d : Corner R (r 0) (l 0) (l 4) := u.order 4
    have f : Corner R (r 1) (m 3) (m 2) := v.order 2
    rw [l0] at d
    rw [m2] at f
    exact corner_left_unique (Corner.rotate R geo.triangular d) f
  have n2 : n 2 = m 5 := by
    have d : Corner R (r 2) (n 2) (n 1) := w.order 1
    have f : Corner R (r 1) (m 0) (m 5) := v.order 5
    rw [n1] at d
    rw [m0] at f
    exact corner_left_unique d (Corner.rotate R geo.triangular f)
  have n4 : n 4 = r 3 := by
    have d : Corner R (r 2) (n 0) (n 4) := w.order 4
    rw [n0] at d
    exact corner_left_unique (Corner.rotate R geo.triangular d) (c.order 2)
  let z : Fin 8 → W := ![m 4,m 5,n 3,r 3,r 4,r 5,l 3,m 3]
  have zc : hubs (r 0) (r 1) (r 2) z = r := by funext i; fin_cases i <;> rfl
  refine ⟨z,⟨zc.symm ▸ c,?_,?_,?_⟩,zc⟩
  · have eq : m = across (r 2) h (r 0) z := by
      funext i
      fin_cases i
      exacts [m0,m1,m2,rfl,rfl,rfl]
    rw [← eq]
    exact v
  · have eq : l = leftRow (r 1) h z := by
      funext i
      fin_cases i
      exacts [l0,l1,l2,rfl,l4]
    rw [← eq]
    exact u
  have eq : n = rightRow h (r 1) z := by
    funext i
    fin_cases i
    exacts [n0,n1,n2,rfl,n4]
  rw [← eq]
  exact w

end Diamond

end
end FourColor.Augment.Local.Port.Dual.Moment
