import MettapediaFourColor.LocalPortJunctionChoices

/-!
# Continuing a row across a spoke

Two consecutive corners at the hub specify the first two and last
entries at its neighbour. Each additional neighbouring row determines
one more entry without making any choice on the exterior.
-/
namespace FourColor.Augment.Local.Port.Wheel.Parallel.Junction
open SimpleGraph Mettapedia.GraphTheory.FourColor
open FourColor.Augment.Local.Port.Dual RimWord Plate
open SimpleGraphDartRotation ExceptionalCoreOrientation ExceptionalCoreCollision
open ExceptionalOverlap Moment
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096

variable {W : Type} [Finite W] {G : SimpleGraph W} [G.LocallyFinite] {R : Data G}
  (geo : WheelGeometricDomain.Data R) {p a b c d h u v : W}

omit [Finite W] [G.LocallyFinite] in
theorem agree {x y : Fin 5 → W} (s : RimAt R p x) (t : RimAt R p y) (e : x 0 = y 0) :
    x = y := by
  have step (i : Fin 5) (k : x i = y i) : x (i+1) = y (i+1) := by
    have r := s.order i
    rw [k] at r
    exact corner_left_unique r (t.order i)
  have f := step 0 e
  have g := step 1 f
  have j := step 2 g
  have l := step 3 j
  funext i
  fin_cases i
  exacts [e, f, g, j, l]

include geo

theorem spoke (size : G.degree p = 5) (left : Corner R h p a) (right : Corner R h d p) :
    ∃ b c, RimAt R p ![h, a, b, c, d] := by
  obtain ⟨r, row, r0, r1⟩ := RimAt.start geo size (Corner.rotate _ geo.triangular left)
  have r4 : r 4 = d := by
    have t : Corner R p (r 0) (r 4) := row.order 4
    rw [r0] at t
    exact distinct_next R t (Corner.rotate _ geo.triangular (Corner.rotate _ geo.triangular right))
  have eq : r = ![h, a, r 2, r 3, d] := by
    funext j
    fin_cases j <;> first | rfl | assumption
  rw [eq] at row
  exact ⟨_,_, row⟩

theorem tip (size : G.degree p = 5) (first : Corner R p a h) (last : Corner R p h d)
    (tail : Corner R p d c) : ∃ b, RimAt R p ![h, a, b, c, d] := by
  obtain ⟨r, row, r0, r1⟩ := RimAt.start geo size first
  have r4 : r 4 = d := by
    have t : Corner R p (r 0) (r 4) := row.order 4
    rw [r0] at t
    exact distinct_next R t last
  have r3 : r 3 = c := by
    have t : Corner R p (r 4) (r 3) := row.order 3
    rw [r4] at t
    exact distinct_next R t tail
  have eq : r = ![h, a, r 2, c, d] := by
    funext j
    fin_cases j <;> first | rfl | assumption
  rw [eq] at row
  exact ⟨_, row⟩

theorem joinSeven (size : G.degree p = 7)
    (first : Corner R p a h) (next : Corner R p b a)
    (prev : Corner R p d c) (last : Corner R p h d) :
    ∃ u v, RimAt R p ![h, a, b, u, v, c, d] := by
  obtain ⟨r, row, r0, r1⟩ := RimAt.start geo size first
  have r2 : r 2 = b := by
    have t : Corner R p (r 2) (r 1) := row.order 1
    rw [r1] at t
    exact corner_left_unique t next
  have r6 : r 6 = d := by
    have t : Corner R p (r 0) (r 6) := row.order 6
    rw [r0] at t
    exact distinct_next R t last
  have r5 : r 5 = c := by
    have t : Corner R p (r 6) (r 5) := row.order 5
    rw [r6] at t
    exact distinct_next R t prev
  have eq : r = ![h, a, b, r 3, r 4, c, d] := by
    funext j
    fin_cases j <;> first | rfl | assumption
  rw [eq] at row
  exact ⟨_,_, row⟩

theorem bridge {x y : W} (size : G.degree p = 7)
    (l : RimAt R a ![h, u, v, b, p]) (r : RimAt R d ![h, p, c, x, y]) :
    ∃ i j, RimAt R p ![h, a, b, i, j, c, d] :=
  joinSeven geo size (Corner.rotate _ geo.triangular (Corner.rotate _ geo.triangular (l.order 4)))
    (Corner.rotate _ geo.triangular (l.order 3))
    (Corner.rotate _ geo.triangular (Corner.rotate _ geo.triangular (r.order 1)))
    (Corner.rotate _ geo.triangular (r.order 0))

end
end FourColor.Augment.Local.Port.Wheel.Parallel.Junction
