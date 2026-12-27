import MettapediaFourColor.StraightPoleShortWing

/-!
# The only long sides are hexagonal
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

variable {b t : W} (apart : ApartAt G v)
    (vw : G.Adj v w) (large : 7 ≤ G.degree w)
    (far : ∀ t : G.Walk w b, 4 ≤ t.length)
include geo apart vw large far

omit [Finite W] in
theorem side_degree (vp : G.Adj v p) (pt : G.Adj p t)
    (tx : G.Adj t x) (xb : G.Adj x b) : G.degree t = 5 ∨ G.degree t = 6 := by
  have ne : v ≠ t := by
    rintro rfl
    exact (by decide : ¬4 ≤ 3) (far (.cons vw.symm (.cons tx (.cons xb .nil))))
  have low : G.degree t ≤ 6 := by
    by_contra! hi
    have eq := apart w t ⟨vw.ne,large,.cons vw .nil,by simp⟩
      ⟨ne,hi,.cons vp (.cons pt .nil),by simp⟩
      ⟨.cons vw.symm (.cons vp (.cons pt .nil)),by simp⟩
    subst t
    exact (by decide : ¬4 ≤ 2) (far (.cons tx (.cons xb .nil)))
  have high := geo.minimum_degree t
  omega

omit geo apart large [Finite W] [G.LocallyFinite] in
theorem far_miss (vp : G.Adj v p) : ¬G.Adj p b := fun e =>
  (by decide : ¬4 ≤ 3) (far (.cons vw.symm (.cons vp (.cons e .nil))))

structure MiddleStar (R : Data G) (v w : W) (u : Fin 7 → W) (x b s t : W) : Prop where
  row : SevenRow R v w u
  degree : G.degree x = 5 ∧ G.degree s = 6 ∧ G.degree t = 6
  far : ∀ k : G.Walk w b, 4 ≤ k.length
  join : Corner R x (u 4) (u 3)
  left : Corner R (u 4) x s ∧ Corner R (u 4) s (u 5)
  right : Corner R (u 3) (u 2) t ∧ Corner R (u 3) t x
  outer : Corner R x t b ∧ Corner R x b s

end
end FourColor.Augment.Local.Straight.Surround
