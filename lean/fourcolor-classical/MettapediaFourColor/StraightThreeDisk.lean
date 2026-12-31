import MettapediaFourColor.LocalPortPentagonTrio
import MettapediaFourColor.StraightSoleSpacing

/-!
# A triangle of pentagons touching two sevens

The middle pentagon touches both sevens. Its two pentagonal
neighbours are private, one to each seven. Three more degrees
follow from their opposite pairs.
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

include geo
theorem nextSeven {d : W} (size : G.degree p = 7)
    (left : Corner R h p a) (right : Corner R h d p) :
    ∃ b c t u, RimAt R p ![h, a, b, c, t, u, d] := by
  obtain ⟨r, row, r0, r1⟩ := RimAt.start geo size (Corner.rotate _ geo.triangular left)
  have r6 : r 6 = d := by
    have e : Corner R p (r 0) (r 6) := row.order 6
    rw [r0] at e
    exact distinct_next R e (Corner.rotate _ geo.triangular (Corner.rotate _ geo.triangular right))
  have eq : r = ![h, a, r 2, r 3, r 4, r 5, d] := by
    funext j
    fin_cases j <;> first | rfl | assumption
  rw [eq] at row
  exact ⟨_, _, _, _, row⟩

theorem three_degrees (safe : PairChecks R)
    (dp : G.degree p = 5) (da : station G a = soleFive) (db : station G b = soleFive)
    (dh : G.degree h = 7) (dk : G.degree k = 7)
    (sa : RimAt R a ![p, h, e, c, b]) (sb : RimAt R b ![p, a, c, f, k]) :
    G.degree e = 6 ∧ G.degree c = 6 ∧ G.degree f = 6 := by
  have ha := (sole_iff.mp da).1
  have hb := (sole_iff.mp db).1
  have le : G.degree e ≤ 6 := side dh da (sa.spoke 1).symm
    (sa.edge geo.triangular 1) (sa.spoke 2)
  have lc : G.degree c ≤ 6 := by
    by_contra! h
    exact (sole_iff.mp da).2.2
      ⟨_,_,sa.dist.ne (by decide : (1 : Fin 5) ≠ 3),sa.spoke 1,dh.ge,sa.spoke 3,h⟩
  have lf : G.degree f ≤ 6 := side dk db (sb.spoke 4).symm
    (sb.edge geo.triangular 3).symm (sb.spoke 3)
  have pe : G.degree e = 5 → 7 ≤ G.degree c := fun low =>
    partners geo safe ha sa 1 low hb
  have pc : G.degree c = 5 → 7 ≤ G.degree b := fun low =>
    partners geo safe ha sa 2 low dp
  have pf : G.degree f = 5 → 7 ≤ G.degree c := fun low =>
    partners geo safe hb sb 0 ha low
  have := geo.minimum_degree e
  have := geo.minimum_degree c
  have := geo.minimum_degree f
  omega

set_option maxHeartbeats 4200000 in
-- Identify the two readings of each shared outer corner.
theorem triangle_disk (safe : PairChecks R) (closed : ClosedFree R)
    (dp : G.degree p = 5) (da : station G a = soleFive) (db : station G b = soleFive)
    (dh : G.degree h = 7) (dk : G.degree k = 7) (dx : G.degree x = 6)
    (s0 : RimAt R p ![a, b, k, x, h]) : False := by
  have va := (sole_iff.mp da).1
  have vb := (sole_iff.mp db).1
  obtain ⟨e,c,s1⟩ := spoke geo va (s0.order 4) (s0.order 0)
  obtain ⟨c',f,s2⟩ := spoke geo vb (s0.order 0) (s0.order 1)
  have ec : c' = c :=
    corner_left_unique (s2.order 1) (Corner.rotate _ geo.triangular (s1.order 3))
  subst c'
  obtain ⟨de,dc,df⟩ := three_degrees geo safe dp da db dh dk s1 s2
  obtain ⟨f',u14,u15,u16,s6⟩ := nextSeven geo dk (s0.order 1) (s0.order 2)
  have ef : f' = f :=
    corner_left_unique (s6.order 1) (Corner.rotate _ geo.triangular (s2.order 3))
  subst f'
  obtain ⟨l7,u17,u18,s7⟩ := nextSix geo dx (s0.order 2) (s0.order 3)
  have m7 : l7 = u16 :=
    corner_left_unique (s7.order 1) (Corner.rotate _ geo.triangular (s6.order 5))
  subst l7
  obtain ⟨l8,u19,u9,e',s8⟩ := nextSeven geo dh (s0.order 3) (s0.order 4)
  have m8 : l8 = u18 :=
    corner_left_unique (s8.order 1) (Corner.rotate _ geo.triangular (s7.order 4))
  subst l8
  have ee : e' = e :=
    distinct_next R (s8.order 5)
      (Corner.rotate _ geo.triangular (Corner.rotate _ geo.triangular (s1.order 1)))
  subst e'
  obtain ⟨l3,u10,u11,s3⟩ := nextSix geo de (s1.order 1) (s1.order 2)
  have m3 : l3 = u9 :=
    corner_left_unique (s3.order 1) (Corner.rotate _ geo.triangular (s8.order 4))
  subst l3
  obtain ⟨l4,u12,r4,s4⟩ := nextSix geo dc (s1.order 2) (s1.order 3)
  have m4 : l4 = u11 :=
    corner_left_unique (s4.order 1) (Corner.rotate _ geo.triangular (s3.order 4))
  subst l4
  have n4 : r4 = f :=
    distinct_next R (s4.order 4)
      (Corner.rotate _ geo.triangular (Corner.rotate _ geo.triangular (s2.order 2)))
  subst r4
  obtain ⟨l5,u13,r5,s5⟩ := nextSix geo df (s2.order 2) (s2.order 3)
  have m5 : l5 = u12 :=
    corner_left_unique (s5.order 1) (Corner.rotate _ geo.triangular (s4.order 3))
  subst l5
  have n5 : r5 = u14 :=
    distinct_next R (s5.order 4)
      (Corner.rotate _ geo.triangular (Corner.rotate _ geo.triangular (s6.order 2)))
  subst r5
  refine closed PentagonTrio.free (z :=
    ![p,a,b,e,c,f,k,x,h,u9,u10,u11,u12,u13,u14,u15,u16,u17,u18,u19]) ⟨?_,?_⟩
  · intro j
    change Fin 9 at j
    fin_cases j
    exacts [dp,va,vb,de,dc,df,dk,dx,dh]
  intro j t
  change Fin 9 at j
  fin_cases j
  · change Fin 5 at t
    fin_cases t
    exacts [s0.order 4, s0.order 3, s0.order 2, s0.order 1, s0.order 0]
  · change Fin 5 at t
    fin_cases t
    exacts [s1.order 4,
      s1.order 3, s1.order 2, s1.order 1, s1.order 0]
  · change Fin 5 at t
    fin_cases t
    exacts [s2.order 4, s2.order 3, s2.order 2, s2.order 1, s2.order 0]
  · change Fin 6 at t
    fin_cases t
    exacts [s3.order 5,
      s3.order 4, s3.order 3, s3.order 2, s3.order 1, s3.order 0]
  · change Fin 6 at t
    fin_cases t
    exacts [s4.order 5,
      s4.order 4, s4.order 3, s4.order 2, s4.order 1, s4.order 0]
  · change Fin 6 at t
    fin_cases t
    exacts [s5.order 5,
      s5.order 4, s5.order 3, s5.order 2, s5.order 1, s5.order 0]
  · change Fin 7 at t
    fin_cases t
    exacts [s6.order 6,
      s6.order 5,
      s6.order 4, s6.order 3, s6.order 2, s6.order 1, s6.order 0]
  · change Fin 6 at t
    fin_cases t
    exacts [s7.order 5,
      s7.order 4, s7.order 3, s7.order 2, s7.order 1, s7.order 0]
  · change Fin 7 at t
    fin_cases t
    exacts [s8.order 6,
      s8.order 5,
      s8.order 4, s8.order 3, s8.order 2, s8.order 1, s8.order 0]

end
end FourColor.Augment.Local.Straight.Surround.Pay.Singles
