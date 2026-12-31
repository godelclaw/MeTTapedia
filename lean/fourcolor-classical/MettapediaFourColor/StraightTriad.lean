import MettapediaFourColor.StraightThreeAccess

/-!
# Three shared neighbours and three tips around a triangle of pentagons
-/
namespace FourColor.Augment.Local.Straight.Surround.Pay.Singles
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open ExceptionalCoreOrientation ExceptionalCoreCollision ExceptionalOverlap EvenWheelBoundaryReading
open Port.Height.Flood Port.Wheel.Parallel Port.Dual Port.Dual.Moment
open Port.Wheel.Parallel.Junction Plate Hinge.Branch Station
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
attribute [local instance] Classical.propDecidable
open Port.Wheel Parallel Ternary

variable {W : Type} [Finite W] {G : SimpleGraph W} [G.LocallyFinite] {R : Data G}
  (geo : WheelGeometricDomain.Data R) {p a b k x h e c f : W}

namespace Flower

/-- The order on the tips is induced by the oriented central triangle. -/
structure Cluster (R : Data G) (p a b k x h e c f : W) : Prop where
  dp : G.degree p = 5
  da : G.degree a = 5
  db : G.degree b = 5
  first : RimAt R p ![a, b, k, x, h]
  second : RimAt R a ![p, h, e, c, b]
  third : RimAt R b ![p, a, c, f, k]

omit [Finite W] in
theorem Cluster.rotate (q : Cluster R p a b k x h e c f) :
    Cluster R a b p h e c f k x := by
  refine ⟨q.da, q.db, q.dp, ?_, ?_, q.first⟩
  · have eq : (fun i : Fin 5 => (![p, h, e, c, b] : Fin 5 → W) (i + 4)) = ![b, p, h, e, c] := by
      funext i
      fin_cases i <;> rfl
    exact eq ▸ q.second.add 4
  have eq : (fun i : Fin 5 => (![p, a, c, f, k] : Fin 5 → W) (i + 1)) = ![a, c, f, k, p] := by
    funext i
    fin_cases i <;> rfl
  exact eq ▸ q.third.add 1

include geo
theorem cluster (dp : G.degree p = 5) (da : G.degree a = 5) (db : G.degree b = 5)
    (turn : Corner R p b a) : ∃ k x h e c f, Cluster R p a b k x h e c f := by
  obtain ⟨r, row, r0, r1⟩ := RimAt.start geo dp turn
  have eq : r = ![a, b, r 2, r 3, r 4] := by
    funext j
    fin_cases j <;> first | exact r0 | exact r1 | rfl
  have s0 : RimAt R p ![a, b, r 2, r 3, r 4] := by rw [← eq]; exact row
  obtain ⟨e, c, s1⟩ := spoke geo da (s0.order 4) (s0.order 0)
  obtain ⟨c', f, s2⟩ := spoke geo db (s0.order 0) (s0.order 1)
  have ec : c' = c :=
    corner_left_unique (s2.order 1) (Corner.rotate _ geo.triangular (s1.order 3))
  subst c'
  exact ⟨_, _, _, _, _, _, dp, da, db, s0, s1, s2⟩

theorem Cluster.bridge (q : Cluster R p a b k x h e c f) (dk : G.degree k = 7) :
    ∃ i j l, RimAt R k ![p, b, f, i, j, l, x] := by
  obtain ⟨f', i, j, l, ord⟩ := nextSeven geo dk (q.first.order 1) (q.first.order 2)
  have ef : f' = f :=
    corner_left_unique (ord.order 1) (Corner.rotate _ geo.triangular (q.third.order 3))
  subst f'
  exact ⟨_, _, _, ord⟩

omit [Finite W] in
theorem Cluster.endpoints {i j l u v w : W} (_q : Cluster R p a b k x h e c f)
    (L : RimAt R k ![p, b, f, i, j, l, x]) (T : RimAt R h ![a, p, x, u, v, w, e]) :
    Corner R x l k ∧ Corner R x h u := by
  constructor
  · exact Corner.rotate _ geo.triangular (L.order 5)
  exact Corner.rotate _ geo.triangular (Corner.rotate _ geo.triangular (T.order 2))

theorem Cluster.five {i j l u v w : W} (q : Cluster R p a b k x h e c f)
    (L : RimAt R k ![p, b, f, i, j, l, x]) (T : RimAt R h ![a, p, x, u, v, w, e])
    (dx : G.degree x = 5) : RimAt R x ![p, k, l, u, h] := by
  obtain ⟨l', u', s⟩ := spoke geo dx (q.first.order 2) (q.first.order 3)
  obtain ⟨left, right⟩ := q.endpoints geo L T
  have e1 : l' = l := corner_left_unique (s.order 1) left
  have e2 : u' = u := distinct_next R (s.order 3) right
  subst l' u'
  exact s

theorem Cluster.six {i j l u v w : W} (q : Cluster R p a b k x h e c f)
    (L : RimAt R k ![p, b, f, i, j, l, x]) (T : RimAt R h ![a, p, x, u, v, w, e])
    (dx : G.degree x = 6) : ∃ m, RimAt R x ![p, k, l, m, u, h] := by
  obtain ⟨l', m, u', s⟩ := nextSix geo dx (q.first.order 2) (q.first.order 3)
  obtain ⟨left, right⟩ := q.endpoints geo L T
  have e1 : l' = l := corner_left_unique (s.order 1) left
  have e2 : u' = u := distinct_next R (s.order 4) right
  subst l' u'
  exact ⟨_, s⟩

end Flower
end
end FourColor.Augment.Local.Straight.Surround.Pay.Singles
