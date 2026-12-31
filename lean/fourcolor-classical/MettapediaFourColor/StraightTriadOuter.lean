import MettapediaFourColor.StraightTriad
import MettapediaFourColor.LocalPortTriadShared
import MettapediaFourColor.LocalPortTriadSingle
import MettapediaFourColor.LocalPortTriadDouble
import MettapediaFourColor.LocalPortTriadEntire

/-!
# The three shared sevens are incompatible with three low tips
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

include geo
theorem Cluster.shared (q : Cluster R p a b k x h e c f) (closed : ClosedFree R)
    (dk : G.degree k = 7) (dh : G.degree h = 7) (dc : G.degree c = 7)
    (dx : G.degree x = 6) (de : G.degree e = 6) (df : G.degree f = 6) : False := by
  obtain ⟨ki, kj, kl, s6⟩ := q.bridge geo dk
  obtain ⟨hu, hv, hw, s8⟩ := q.rotate.bridge geo dh
  obtain ⟨ci, cj, cl, s4⟩ := q.rotate.rotate.bridge geo dc
  obtain ⟨xm, s7⟩ := q.six geo s6 s8 dx
  obtain ⟨em, s3⟩ := q.rotate.six geo s8 s4 de
  obtain ⟨fm, s5⟩ := q.rotate.rotate.six geo s4 s6 df
  refine closed TriadShared.free (z :=
    ![p, a, b, e, c, f, k, x, h, hw, em, ci, cj, cl, fm, ki, kj, kl, xm, hu, hv]) ⟨?_, ?_⟩
  · intro j
    change Fin 9 at j
    fin_cases j
    exacts [q.dp, q.da, q.db, de, dc, df, dk, dx, dh]
  intro j t
  change Fin 9 at j
  fin_cases j
  · change Fin 5 at t
    fin_cases t
    exacts [q.first.order 4, q.first.order 3, q.first.order 2,
      q.first.order 1, q.first.order 0]
  · change Fin 5 at t
    fin_cases t
    exacts [q.second.order 4, q.second.order 3, q.second.order 2,
      q.second.order 1, q.second.order 0]
  · change Fin 5 at t
    fin_cases t
    exacts [q.third.order 4, q.third.order 3, q.third.order 2,
      q.third.order 1, q.third.order 0]
  · change Fin 6 at t
    fin_cases t
    exacts [s3.order 5, s3.order 4, s3.order 3, s3.order 2, s3.order 1,
      s3.order 0]
  · change Fin 7 at t
    fin_cases t
    exacts [s4.order 0, s4.order 6, s4.order 5, s4.order 4, s4.order 3,
      s4.order 2, s4.order 1]
  · change Fin 6 at t
    fin_cases t
    exacts [s5.order 5, s5.order 4, s5.order 3, s5.order 2, s5.order 1,
      s5.order 0]
  · change Fin 7 at t
    fin_cases t
    exacts [s6.order 6, s6.order 5, s6.order 4, s6.order 3, s6.order 2,
      s6.order 1, s6.order 0]
  · change Fin 6 at t
    fin_cases t
    exacts [s7.order 5, s7.order 4, s7.order 3, s7.order 2, s7.order 1,
      s7.order 0]
  · change Fin 7 at t
    fin_cases t
    exacts [s8.order 0, s8.order 6, s8.order 5, s8.order 4, s8.order 3,
      s8.order 2, s8.order 1]

theorem Cluster.single (q : Cluster R p a b k x h e c f) (closed : ClosedFree R)
    (dk : G.degree k = 7) (dh : G.degree h = 7) (dc : G.degree c = 7)
    (dx : G.degree x = 5) (de : G.degree e = 6) (df : G.degree f = 6) : False := by
  obtain ⟨ki, kj, kl, s6⟩ := q.bridge geo dk
  obtain ⟨hu, hv, hw, s8⟩ := q.rotate.bridge geo dh
  obtain ⟨ci, cj, cl, s4⟩ := q.rotate.rotate.bridge geo dc
  have s7 := q.five geo s6 s8 dx
  obtain ⟨em, s3⟩ := q.rotate.six geo s8 s4 de
  obtain ⟨fm, s5⟩ := q.rotate.rotate.six geo s4 s6 df
  refine closed TriadSingle.free (z :=
    ![p, a, b, e, c, f, k, x, h, hw, em, ci, cj, cl, fm, ki, kj, kl, hu, hv]) ⟨?_, ?_⟩
  · intro j
    change Fin 9 at j
    fin_cases j
    exacts [q.dp, q.da, q.db, de, dc, df, dk, dx, dh]
  intro j t
  change Fin 9 at j
  fin_cases j
  · change Fin 5 at t
    fin_cases t
    exacts [q.first.order 4, q.first.order 3, q.first.order 2,
      q.first.order 1, q.first.order 0]
  · change Fin 5 at t
    fin_cases t
    exacts [q.second.order 4, q.second.order 3, q.second.order 2,
      q.second.order 1, q.second.order 0]
  · change Fin 5 at t
    fin_cases t
    exacts [q.third.order 4, q.third.order 3, q.third.order 2,
      q.third.order 1, q.third.order 0]
  · change Fin 6 at t
    fin_cases t
    exacts [s3.order 5, s3.order 4, s3.order 3, s3.order 2, s3.order 1,
      s3.order 0]
  · change Fin 7 at t
    fin_cases t
    exacts [s4.order 0, s4.order 6, s4.order 5, s4.order 4, s4.order 3,
      s4.order 2, s4.order 1]
  · change Fin 6 at t
    fin_cases t
    exacts [s5.order 5, s5.order 4, s5.order 3, s5.order 2, s5.order 1,
      s5.order 0]
  · change Fin 7 at t
    fin_cases t
    exacts [s6.order 6, s6.order 5, s6.order 4, s6.order 3, s6.order 2,
      s6.order 1, s6.order 0]
  · change Fin 5 at t
    fin_cases t
    exacts [s7.order 4, s7.order 3, s7.order 2, s7.order 1, s7.order 0]
  · change Fin 7 at t
    fin_cases t
    exacts [s8.order 0, s8.order 6, s8.order 5, s8.order 4, s8.order 3,
      s8.order 2, s8.order 1]

theorem Cluster.double (q : Cluster R p a b k x h e c f) (closed : ClosedFree R)
    (dk : G.degree k = 7) (dh : G.degree h = 7) (dc : G.degree c = 7)
    (dx : G.degree x = 5) (de : G.degree e = 6) (df : G.degree f = 5) : False := by
  obtain ⟨ki, kj, kl, s6⟩ := q.bridge geo dk
  obtain ⟨hu, hv, hw, s8⟩ := q.rotate.bridge geo dh
  obtain ⟨ci, cj, cl, s4⟩ := q.rotate.rotate.bridge geo dc
  have s7 := q.five geo s6 s8 dx
  obtain ⟨em, s3⟩ := q.rotate.six geo s8 s4 de
  have s5 := q.rotate.rotate.five geo s4 s6 df
  refine closed TriadDouble.free (z :=
    ![p, a, b, e, c, f, k, x, h, hw, em, ci, cj, cl, ki, kj, kl, hu, hv]) ⟨?_, ?_⟩
  · intro j
    change Fin 9 at j
    fin_cases j
    exacts [q.dp, q.da, q.db, de, dc, df, dk, dx, dh]
  intro j t
  change Fin 9 at j
  fin_cases j
  · change Fin 5 at t
    fin_cases t
    exacts [q.first.order 4, q.first.order 3, q.first.order 2,
      q.first.order 1, q.first.order 0]
  · change Fin 5 at t
    fin_cases t
    exacts [q.second.order 4, q.second.order 3, q.second.order 2,
      q.second.order 1, q.second.order 0]
  · change Fin 5 at t
    fin_cases t
    exacts [q.third.order 4, q.third.order 3, q.third.order 2,
      q.third.order 1, q.third.order 0]
  · change Fin 6 at t
    fin_cases t
    exacts [s3.order 5, s3.order 4, s3.order 3, s3.order 2, s3.order 1,
      s3.order 0]
  · change Fin 7 at t
    fin_cases t
    exacts [s4.order 0, s4.order 6, s4.order 5, s4.order 4, s4.order 3,
      s4.order 2, s4.order 1]
  · change Fin 5 at t
    fin_cases t
    exacts [s5.order 4, s5.order 3, s5.order 2, s5.order 1, s5.order 0]
  · change Fin 7 at t
    fin_cases t
    exacts [s6.order 6, s6.order 5, s6.order 4, s6.order 3, s6.order 2,
      s6.order 1, s6.order 0]
  · change Fin 5 at t
    fin_cases t
    exacts [s7.order 4, s7.order 3, s7.order 2, s7.order 1, s7.order 0]
  · change Fin 7 at t
    fin_cases t
    exacts [s8.order 0, s8.order 6, s8.order 5, s8.order 4, s8.order 3,
      s8.order 2, s8.order 1]

theorem Cluster.entire (q : Cluster R p a b k x h e c f) (closed : ClosedFree R)
    (dk : G.degree k = 7) (dh : G.degree h = 7) (dc : G.degree c = 7)
    (dx : G.degree x = 5) (de : G.degree e = 5) (df : G.degree f = 5) : False := by
  obtain ⟨ki, kj, kl, s6⟩ := q.bridge geo dk
  obtain ⟨hu, hv, hw, s8⟩ := q.rotate.bridge geo dh
  obtain ⟨ci, cj, cl, s4⟩ := q.rotate.rotate.bridge geo dc
  have s7 := q.five geo s6 s8 dx
  have s3 := q.rotate.five geo s8 s4 de
  have s5 := q.rotate.rotate.five geo s4 s6 df
  refine closed TriadEntire.free (z :=
    ![p, a, b, e, c, f, k, x, h, hw, ci, cj, cl, ki, kj, kl, hu, hv]) ⟨?_, ?_⟩
  · intro j
    change Fin 9 at j
    fin_cases j
    exacts [q.dp, q.da, q.db, de, dc, df, dk, dx, dh]
  intro j t
  change Fin 9 at j
  fin_cases j
  · change Fin 5 at t
    fin_cases t
    exacts [q.first.order 4, q.first.order 3, q.first.order 2,
      q.first.order 1, q.first.order 0]
  · change Fin 5 at t
    fin_cases t
    exacts [q.second.order 4, q.second.order 3, q.second.order 2,
      q.second.order 1, q.second.order 0]
  · change Fin 5 at t
    fin_cases t
    exacts [q.third.order 4, q.third.order 3, q.third.order 2,
      q.third.order 1, q.third.order 0]
  · change Fin 5 at t
    fin_cases t
    exacts [s3.order 4, s3.order 3, s3.order 2, s3.order 1, s3.order 0]
  · change Fin 7 at t
    fin_cases t
    exacts [s4.order 0, s4.order 6, s4.order 5, s4.order 4, s4.order 3,
      s4.order 2, s4.order 1]
  · change Fin 5 at t
    fin_cases t
    exacts [s5.order 4, s5.order 3, s5.order 2, s5.order 1, s5.order 0]
  · change Fin 7 at t
    fin_cases t
    exacts [s6.order 6, s6.order 5, s6.order 4, s6.order 3, s6.order 2,
      s6.order 1, s6.order 0]
  · change Fin 5 at t
    fin_cases t
    exacts [s7.order 4, s7.order 3, s7.order 2, s7.order 1, s7.order 0]
  · change Fin 7 at t
    fin_cases t
    exacts [s8.order 0, s8.order 6, s8.order 5, s8.order 4, s8.order 3,
      s8.order 2, s8.order 1]

theorem Cluster.corners (q : Cluster R p a b k x h e c f) (closed : ClosedFree R)
    (dk : G.degree k = 7) (dh : G.degree h = 7) (dc : G.degree c = 7)
    (dx : G.degree x ≤ 6) (de : G.degree e ≤ 6) (df : G.degree f ≤ 6) : False := by
  have two (t) (le : G.degree t ≤ 6) : G.degree t = 5 ∨ G.degree t = 6 := by
    have := geo.minimum_degree t
    omega
  rcases two x dx with u | u <;> rcases two e de with v | v <;> rcases two f df with w | w
  · exact q.entire geo closed dk dh dc u v w
  · exact q.rotate.double geo closed dh dc dk v w u
  · exact q.double geo closed dk dh dc u v w
  · exact q.single geo closed dk dh dc u v w
  · exact q.rotate.rotate.double geo closed dc dk dh w u v
  · exact q.rotate.single geo closed dh dc dk v w u
  · exact q.rotate.rotate.single geo closed dc dk dh w u v
  exact q.shared geo closed dk dh dc u v w

end Flower
end
end FourColor.Augment.Local.Straight.Surround.Pay.Singles
