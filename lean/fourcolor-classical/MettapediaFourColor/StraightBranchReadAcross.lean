import MettapediaFourColor.StraightBranchWide
import MettapediaFourColor.LocalPortWideAcrossFour
import MettapediaFourColor.LocalPortWideAcrossTwo

/-!
# Following the two ends of a heavy octagon onto its neighbour
-/
namespace FourColor.Augment.Local.Straight.Surround.Hinge.Branch
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open ExceptionalCoreOrientation ExceptionalCoreCollision ExceptionalOverlap
open Port.Wheel.Parallel Port.Dual Port.Dual.Moment Port.Wheel.Parallel.Junction
open Plate EndCount LeafPay
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
attribute [local instance] Classical.propDecidable

variable {W : Type} {G : SimpleGraph W} [G.LocallyFinite] {R : Data G}
  (geo : WheelGeometricDomain.Data R) {p a b c d h g x y z u v t q w e i j k l : W}

namespace Wide
variable [Finite W]
include geo

omit [Finite W] in
theorem coincide {s : Fin 8 → W}
    (l : RimAt R a ![h, b, c, u, g]) (r : RimAt R x ![h, g, v, y, z])
    (row : RimAt R g s) (start : s 0 = h) :
    s 2 = u ∧ s 6 = v ∧ RimAt R g ![h, a, u, s 3, s 4, s 5, v, x] := by
  have one : s 1 = a := by
    have e : Corner R g (s 1) (s 0) := row.order 0
    rw [start] at e
    exact corner_left_unique e
      (Corner.rotate _ geo.triangular (Corner.rotate _ geo.triangular (l.order 4)))
  have two : s 2 = u := by
    have e : Corner R g (s 2) (s 1) := row.order 1
    rw [one] at e
    exact corner_left_unique e (Corner.rotate _ geo.triangular (l.order 3))
  have seven : s 7 = x := by
    have e : Corner R g (s 0) (s 7) := row.order 7
    rw [start] at e
    exact distinct_next R e (Corner.rotate _ geo.triangular (r.order 0))
  have six : s 6 = v := by
    have e : Corner R g (s 7) (s 6) := row.order 6
    rw [seven] at e
    exact distinct_next R e
      (Corner.rotate _ geo.triangular (Corner.rotate _ geo.triangular (r.order 1)))
  have eq : s = ![h, a, u, s 3, s 4, s 5, v, x] := by
    funext j
    fin_cases j <;> first | rfl | assumption
  rw [eq] at row
  exact ⟨two, six, row⟩


set_option maxHeartbeats 2100000 in
-- Across two octagons toward the quartet.
theorem blockAcrossFour {r : Fin 8 → W} (dh : G.degree h = 8) (row : RimAt R h r)
    (no : Stopped R)
    (v0 : G.degree (r 0) = 5) (v1 : G.degree (r 1) = 5)
    (v2 : G.degree (r 2) = 5) (v3 : G.degree (r 3) = 5)
    (v5 : G.degree (r 5) = 5) (v6 : G.degree (r 6) = 5)
    (v4 : G.degree (r 4) = 8) {t : Fin 8 → W}
    (across : RimAt R (r 4) t) (start : t 0 = h)
    (a : G.degree (t 2) = 5) (b : G.degree (t 3) = 5) : False := by
  obtain ⟨l0, t0, s0⟩ := spoke geo v0 (row.order 7) (row.order 0)
  obtain ⟨l1, t1, s1⟩ := spoke geo v1 (row.order 0) (row.order 1)
  have e1 : l1 = t0 :=
    corner_left_unique (s1.order 1) (Corner.rotate _ geo.triangular (s0.order 3))
  subst l1
  obtain ⟨l2, t2, s2⟩ := spoke geo v2 (row.order 1) (row.order 2)
  have e2 : l2 = t1 :=
    corner_left_unique (s2.order 1) (Corner.rotate _ geo.triangular (s1.order 3))
  subst l2
  obtain ⟨l3, t3, s3⟩ := spoke geo v3 (row.order 2) (row.order 3)
  have e3 : l3 = t2 :=
    corner_left_unique (s3.order 1) (Corner.rotate _ geo.triangular (s2.order 3))
  subst l3
  obtain ⟨l5, t5, s5⟩ := spoke geo v5 (row.order 4) (row.order 5)
  obtain ⟨l6, t6, s6⟩ := spoke geo v6 (row.order 5) (row.order 6)
  have e6 : l6 = t5 :=
    corner_left_unique (s6.order 1) (Corner.rotate _ geo.triangular (s5.order 3))
  subst l6
  obtain ⟨eL, eR, S⟩ := coincide geo s3 s5 across start
  obtain ⟨m, M⟩ := onRight geo (eL ▸ a) s3 (S.order 2)
  obtain ⟨n, N⟩ := onRight geo b M (S.order 3)
  refine no AcrossFour.contract (z :=
    ![h, r 0, r 1, r 2, r 3, r 5, r 6, r 4, t3, t 3, l0,
      t0, t1, t2, m, n, t 4, t 5, l5, t5, t6, r 7]) ⟨?_, ?_⟩
  · intro j
    change Fin 10 at j
    fin_cases j
    exacts [dh, v0, v1, v2, v3, v5, v6, v4, eL ▸ a, b]
  intro j u
  change Fin 10 at j
  fin_cases j
  · change Fin 8 at u
    fin_cases u
    exacts [row.order 7, row.order 6, row.order 5, row.order 4, row.order 3,
        row.order 2, row.order 1, row.order 0]
  · change Fin 5 at u
    fin_cases u
    exacts [s0.order 4, s0.order 3, s0.order 2, s0.order 1, s0.order 0]
  · change Fin 5 at u
    fin_cases u
    exacts [s1.order 4, s1.order 3, s1.order 2, s1.order 1, s1.order 0]
  · change Fin 5 at u
    fin_cases u
    exacts [s2.order 4, s2.order 3, s2.order 2, s2.order 1, s2.order 0]
  · change Fin 5 at u
    fin_cases u
    exacts [s3.order 4, s3.order 3, s3.order 2, s3.order 1, s3.order 0]
  · change Fin 5 at u
    fin_cases u
    exacts [s5.order 4, s5.order 3, s5.order 2, s5.order 1, s5.order 0]
  · change Fin 5 at u
    fin_cases u
    exacts [s6.order 4, s6.order 3, s6.order 2, s6.order 1, s6.order 0]
  · change Fin 8 at u
    fin_cases u
    exacts [S.order 7, S.order 6, S.order 5, S.order 4, S.order 3,
        S.order 2, S.order 1, S.order 0]
  · change Fin 5 at u
    fin_cases u
    exacts [M.order 4, M.order 3, M.order 2, M.order 1, M.order 0]
  · change Fin 5 at u
    fin_cases u
    exacts [N.order 3, N.order 2, N.order 1, N.order 0, N.order 4]

set_option maxHeartbeats 2100000 in
-- Across two octagons toward the pair.
theorem blockAcrossTwo {r : Fin 8 → W} (dh : G.degree h = 8) (row : RimAt R h r)
    (no : Stopped R)
    (v0 : G.degree (r 0) = 5) (v1 : G.degree (r 1) = 5)
    (v2 : G.degree (r 2) = 5) (v3 : G.degree (r 3) = 5)
    (v5 : G.degree (r 5) = 5) (v6 : G.degree (r 6) = 5)
    (v4 : G.degree (r 4) = 8) {t : Fin 8 → W}
    (across : RimAt R (r 4) t) (start : t 0 = h)
    (a : G.degree (t 6) = 5) (b : G.degree (t 5) = 5) : False := by
  obtain ⟨l0, t0, s0⟩ := spoke geo v0 (row.order 7) (row.order 0)
  obtain ⟨l1, t1, s1⟩ := spoke geo v1 (row.order 0) (row.order 1)
  have e1 : l1 = t0 :=
    corner_left_unique (s1.order 1) (Corner.rotate _ geo.triangular (s0.order 3))
  subst l1
  obtain ⟨l2, t2, s2⟩ := spoke geo v2 (row.order 1) (row.order 2)
  have e2 : l2 = t1 :=
    corner_left_unique (s2.order 1) (Corner.rotate _ geo.triangular (s1.order 3))
  subst l2
  obtain ⟨l3, t3, s3⟩ := spoke geo v3 (row.order 2) (row.order 3)
  have e3 : l3 = t2 :=
    corner_left_unique (s3.order 1) (Corner.rotate _ geo.triangular (s2.order 3))
  subst l3
  obtain ⟨l5, t5, s5⟩ := spoke geo v5 (row.order 4) (row.order 5)
  obtain ⟨l6, t6, s6⟩ := spoke geo v6 (row.order 5) (row.order 6)
  have e6 : l6 = t5 :=
    corner_left_unique (s6.order 1) (Corner.rotate _ geo.triangular (s5.order 3))
  subst l6
  obtain ⟨eL, eR, S⟩ := coincide geo s3 s5 across start
  obtain ⟨m, M⟩ := onLeft geo (eR ▸ a) s5 (S.order 5)
  have shifted : RimAt R l5 ![r 5, r 4, t 5, m, t5] := by
    have e : (fun i => (![r 4, t 5, m, t5, r 5] : Fin 5 → W) (i+4)) =
        ![r 5, r 4, t 5, m, t5] := by funext i; fin_cases i <;> rfl
    rw [← e]
    exact M.add 4
  obtain ⟨n, N⟩ := onLeft geo b shifted (S.order 4)
  refine no AcrossTwo.contract (z :=
    ![h, r 0, r 1, r 2, r 3, r 5, r 6, r 4, t 5, l5, l0,
      t0, t1, t2, t3, t 3, t 4, n, m, t5, t6, r 7]) ⟨?_, ?_⟩
  · intro j
    change Fin 10 at j
    fin_cases j
    exacts [dh, v0, v1, v2, v3, v5, v6, v4, b, eR ▸ a]
  intro j u
  change Fin 10 at j
  fin_cases j
  · change Fin 8 at u
    fin_cases u
    exacts [row.order 7, row.order 6, row.order 5, row.order 4, row.order 3,
        row.order 2, row.order 1, row.order 0]
  · change Fin 5 at u
    fin_cases u
    exacts [s0.order 4, s0.order 3, s0.order 2, s0.order 1, s0.order 0]
  · change Fin 5 at u
    fin_cases u
    exacts [s1.order 4, s1.order 3, s1.order 2, s1.order 1, s1.order 0]
  · change Fin 5 at u
    fin_cases u
    exacts [s2.order 4, s2.order 3, s2.order 2, s2.order 1, s2.order 0]
  · change Fin 5 at u
    fin_cases u
    exacts [s3.order 4, s3.order 3, s3.order 2, s3.order 1, s3.order 0]
  · change Fin 5 at u
    fin_cases u
    exacts [s5.order 4, s5.order 3, s5.order 2, s5.order 1, s5.order 0]
  · change Fin 5 at u
    fin_cases u
    exacts [s6.order 4, s6.order 3, s6.order 2, s6.order 1, s6.order 0]
  · change Fin 8 at u
    fin_cases u
    exacts [S.order 7, S.order 6, S.order 5, S.order 4, S.order 3,
        S.order 2, S.order 1, S.order 0]
  · change Fin 5 at u
    fin_cases u
    exacts [N.order 4, N.order 3, N.order 2, N.order 1, N.order 0]
  · change Fin 5 at u
    fin_cases u
    exacts [M.order 3, M.order 2, M.order 1, M.order 0, M.order 4]

end Wide

end
end FourColor.Augment.Local.Straight.Surround.Hinge.Branch
