import MettapediaFourColor.StraightPoleSevenRow
import MettapediaFourColor.LocalPortWingsChart

/-!
# The pentagonal pair determines a distant second large vertex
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
include geo

omit [Finite W] in
theorem turn_back {a b c d : W} (s : Corner R a b c) (t : Corner R a d c) : b = d :=
  distinct_next R (Corner.rotate R geo.triangular (Corner.rotate R geo.triangular s))
    (Corner.rotate R geo.triangular (Corner.rotate R geo.triangular t))

omit [Finite W] in
theorem turn_over {a b c d : W} (s : Corner R a b c)
    (db : G.Adj d b) (dc : G.Adj d c) (ne : a ≠ d) : Corner R d c b := by
  rcases geo.triangle_facial d b c db (Corner.rotate R geo.triangular s).1 dc.symm with t|t
  · exact (ne (distinct_next R (Corner.rotate R geo.triangular s)
      (Corner.rotate R geo.triangular t))).elim
  exact t

theorem distant (cov : Covered G) (apart : ApartAt G v)
    (vw : G.Adj v w) (large : 7 ≤ G.degree w) (high : 7 ≤ G.degree v)
    (corner : Corner R v q p) (dp : G.degree p = 5) (dq : G.degree q = 5) :
    ∃ b x, 7 ≤ G.degree b ∧ G.degree x = 5 ∧ G.Adj x b ∧ Corner R x p q ∧
      ∀ t : G.Walk w b, 4 ≤ t.length := by
  have vp := (Corner.rotate R geo.triangular (Corner.rotate R geo.triangular corner)).1.symm
  have vq := corner.1
  have pq := (Corner.rotate R geo.triangular corner).1.symm
  obtain ⟨a,pa,_⟩ := outer_edge geo dp vp pq vq
  obtain ⟨b,t,h⟩ := outer_light vp dp pa cov
  have away := no_corner_five geo cov vw large apart vp dp
  have ne : w ≠ b := by
    rintro rfl
    have wa := h.resolve_left (fun eq => away (eq ▸ pa.1.symm))
    exact (geo.four_cycle_chord _ _ _ _ vw wa pa.1.symm vp.symm
      pa.2.1.symm (show w ≠ p by intro e; subst w; omega)).elim pa.2.2 away
  have far (u : G.Walk w b) : 4 ≤ u.length :=
    le_of_not_gt fun s =>
      ne (apart _ _ ⟨vw.ne,large,.cons vw .nil,by simp⟩ t ⟨u,by omega⟩)
  have miss : ¬G.Adj b p := fun e => (by decide : ¬4 ≤ 3)
    (far (.cons vw.symm (.cons vp (.cons e.symm .nil))))
  have s := shadow_extend geo apart cov vp dp pa t h
  have l := shadow_next geo apart cov vp vq dp dq pq s
  obtain ⟨x,dx,xp,xq,xb⟩ := behind_edge geo s.behind l.behind vp vq pq dp dq miss
  exact ⟨b,x,t.2.1,dx,xb,turn_over geo corner xq xp (by intro eq; subst x; omega),far⟩

end
end FourColor.Augment.Local.Straight.Surround
