import MettapediaFourColor.LocalPortDoubleCrown
import MettapediaFourColor.StraightThreeDisk
import MettapediaFourColor.StraightExcessRates

/-!
# Opposite pentagon pairs cannot both be extended
-/
namespace FourColor.Augment.Local.Straight.Surround.Pay.Angle.Isolated.Rebate
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open ExceptionalCoreOrientation ExceptionalCoreCollision ExceptionalOverlap EvenWheelBoundaryReading
open Port.Height.Flood Port.Wheel.Parallel Port.Dual Port.Dual.Moment
open Port.Wheel.Parallel.Junction hiding none
open Plate Hinge.Branch Station
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
attribute [local instance] Classical.propDecidable
open Port.Wheel Parallel Ternary

open View

open DoubleCrown

variable {W : Type} {G : SimpleGraph W} [G.LocallyFinite] {R : Data G}
  (geo : WheelGeometricDomain.Data R)

def NoCrown (R : Data G) :=
  ∀ z, 7 ≤ G.degree (z (frame.rim 4)) → ¬frame.Chart R z

variable [Finite W]
include geo

theorem read_tip (d : G.Dart) {a b c k p : W} (size : G.degree d.snd = 5)
    (link : d.snd = a)
    (s1 : RimAt R a ![d.fst, k, c, p, b]) (marked : farL R d.symm = 5) : G.degree p = 5 := by
  subst a
  have eq : ![d.fst, k, c, p, b] = places (n := 0) R d.symm :=
    Junction.agree s1 (ordered geo d.symm size) rfl
  have hh := (window_zero geo d.symm (n := 0) size).2.2.1
  rw [marked] at hh
  have t := (tier_of (geo.minimum_degree _)).1.mp hh.symm
  rw [← eq] at t
  exact t

set_option maxHeartbeats 3200000 in
-- Verify all seven rotations in the same disk.
theorem no_double (rule : NoCrown R) {v a b h c d k : W}
    (size : G.degree v = 6) (s0 : RimAt R v ![a, b, h, c, d, k])
    (da : G.degree a = 5) (db : G.degree b = 5)
    (dh : 7 ≤ G.degree h) (dc : G.degree c = 5) (dd : G.degree d = 5)
    (f : farL R (⟨(v, a), s0.spoke 0⟩ : G.Dart).symm = 5)
    (g : farL R (⟨(v, c), s0.spoke 3⟩ : G.Dart).symm = 5) : False := by
  obtain ⟨w,p,s1⟩ := Junction.spoke geo da (s0.order 5) (s0.order 0)
  obtain ⟨p',y,s2⟩ := Junction.spoke geo db (s0.order 0) (s0.order 1)
  have ep : p' = p :=
    corner_left_unique (s2.order 1) (Corner.rotate _ geo.triangular (s1.order 3))
  subst p'
  obtain ⟨z,q,s3⟩ := Junction.spoke geo dc (s0.order 2) (s0.order 3)
  obtain ⟨q',u,s4⟩ := Junction.spoke geo dd (s0.order 3) (s0.order 4)
  have eq : q' = q :=
    corner_left_unique (s4.order 1) (Corner.rotate _ geo.triangular (s3.order 3))
  subst q'
  have dp : G.degree p = 5 := read_tip geo ⟨(v,a),s0.spoke 0⟩ da rfl s1 f
  have dq : G.degree q = 5 := read_tip geo ⟨(v,c),s0.spoke 3⟩ dc rfl s3 g
  obtain ⟨i,y',s5⟩ := Junction.spoke geo dp (s1.order 2) (s1.order 3)
  have ey : y' = y := distinct_next R (s5.order 3)
    (Corner.rotate _ geo.triangular (Corner.rotate _ geo.triangular (s2.order 2)))
  subst y'
  obtain ⟨j,u',s6⟩ := Junction.spoke geo dq (s3.order 2) (s3.order 3)
  have eu : u' = u := distinct_next R (s6.order 3)
    (Corner.rotate _ geo.triangular (Corner.rotate _ geo.triangular (s4.order 2)))
  subst u'
  refine rule ![v,a,b,c,d,p,q,k,w,i,y,h,z,j,u] dh ⟨?_,?_⟩
  · intro l
    change Fin 7 at l
    fin_cases l
    exacts [size,da,db,dc,dd,dp,dq]
  intro l j
  change Fin 7 at l
  fin_cases l
  · change Fin 6 at j
    fin_cases j
    exacts [s0.order 5, s0.order 4, s0.order 3, s0.order 2, s0.order 1, s0.order 0]
  · change Fin 5 at j
    fin_cases j
    exacts [s1.order 4, s1.order 3, s1.order 2, s1.order 1, s1.order 0]
  · change Fin 5 at j
    fin_cases j
    exacts [s2.order 4, s2.order 3, s2.order 2, s2.order 1, s2.order 0]
  · change Fin 5 at j
    fin_cases j
    exacts [s3.order 4, s3.order 3, s3.order 2, s3.order 1, s3.order 0]
  · change Fin 5 at j
    fin_cases j
    exacts [s4.order 4, s4.order 3, s4.order 2, s4.order 1, s4.order 0]
  · change Fin 5 at j
    fin_cases j
    exacts [s5.order 4, s5.order 3, s5.order 2, s5.order 1, s5.order 0]
  · change Fin 5 at j
    fin_cases j
    exacts [s6.order 4, s6.order 3, s6.order 2, s6.order 1, s6.order 0]

end
end FourColor.Augment.Local.Straight.Surround.Pay.Angle.Isolated.Rebate
