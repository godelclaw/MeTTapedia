import MettapediaFourColor.LocalPortJunctionTipsRows
import MettapediaFourColor.LocalPortJunctionOctagonSupply

/-!
# Two marked singletons suffice

With three singleton fives, the two positions sharing both short
gaps determine where the extra tips occur. No condition on the
third pentagon is used beyond its degree.
-/
namespace FourColor.Augment.Local.Port.Wheel.Parallel.Junction
open SimpleGraph Mettapedia.GraphTheory.FourColor
open FourColor.Augment.Local.Port.Dual RimWord Plate
open SimpleGraphDartRotation ExceptionalCoreOrientation ExceptionalCoreCollision
open ExceptionalOverlap Moment
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096

def Tips {W : Type} {G : SimpleGraph W} [G.LocallyFinite] (R : Data G) (h p : W) : Prop :=
  Middle R h p ∧ Sevens R h p

variable {W : Type} [Finite W] {G : SimpleGraph W} [G.LocallyFinite] {R : Data G}
  (geo : WheelGeometricDomain.Data R) {p a b c d h u v t : W}
  {r : Fin 7 → W} (dh : G.degree h = 7) (row : RimAt R h r)

def OuterTips.Found (R : Data G) (h : W) : Prop :=
  ∃ z, Chart OuterTips.frame R z ∧ z (OuterTips.frame.base (0 : Fin 8)) = h

def InnerTips.Found (R : Data G) (h : W) : Prop :=
  ∃ z, Chart InnerTips.frame R z ∧ z (InnerTips.frame.base (0 : Fin 10)) = h

def Pattern (R : Data G) (h : W) : Prop :=
  OuterTips.Found R h ∨ InnerTips.Found R h ∨ InnerTips.Found (reflect R) h

include geo dh row

set_option maxHeartbeats 1300000 in
-- Instantiate all eight oriented rows on the same stars.
theorem OuterTips.supply (one : Tips R h (r 1)) (four : Tips R h (r 4))
    (dq : G.degree (r 6) = 5) : Found R h := by
  obtain ⟨l, b, rp, _, dl, _, _⟩ := middleRow geo one.1 (row.order 0) (row.order 1)
  obtain ⟨e, s, ru, _, _, ds, _⟩ := middleRow geo four.1 (row.order 3) (row.order 4)
  obtain ⟨j, k, rq⟩ := spoke geo dq (row.order 5) (row.order 6)
  have da := (bothSeven geo one.1 one.2 (row.order 0) (row.order 1)).1
  have dg := (bothSeven geo four.1 four.2 (row.order 3) (row.order 4)).2
  obtain ⟨i, o, ra⟩ := bridge geo da rq rp
  obtain ⟨m, n, rg⟩ := bridge geo dg ru rq
  obtain ⟨x, rl⟩ := onLeft geo dl rp (ra.order 4)
  obtain ⟨f, rs⟩ := onRight geo ds ru (rg.order 2)
  have rh : RimAt R h ![r 0, r 1, r 2, r 3, r 4, r 5, r 6] :=
    (show r = ![r 0, r 1, r 2, r 3, r 4, r 5, r 6] from by funext i; fin_cases i <;> rfl) ▸ row
  exact ⟨_, assemble rh ru rq rp rs rl rg ra dh four.1.1 dq one.1.1 ds dl dg da, rfl⟩

set_option maxHeartbeats 1500000 in
-- The two rows on the inside share exactly the previously found tip.
theorem InnerTips.supply (dp : G.degree (r 1) = 5) (four : Middle R h (r 4))
    (six : Tips R h (r 6)) : Found R h := by
  obtain ⟨l, b, rp⟩ := spoke geo dp (row.order 0) (row.order 1)
  obtain ⟨e, s, ru, _, de, ds, _⟩ := middleRow geo four (row.order 3) (row.order 4)
  obtain ⟨j, k, rq, _, dj, dk, _⟩ := middleRow geo six.1 (row.order 5) (row.order 6)
  obtain ⟨dg, da⟩ := bothSeven geo six.1 six.2 (row.order 5) (row.order 6)
  obtain ⟨i, o, ra⟩ := bridge geo da rq rp
  obtain ⟨m, n, rg⟩ := bridge geo dg ru rq
  obtain ⟨y, rs⟩ := onRight geo ds ru (rg.order 2)
  obtain ⟨f, re⟩ := tip geo de (Corner.rotate _ geo.triangular (ru.order 1))
    (Corner.rotate _ geo.triangular (Corner.rotate _ geo.triangular (ru.order 2)))
    (Corner.rotate _ geo.triangular (Corner.rotate _ geo.triangular (rs.order 1)))
  obtain ⟨v, rk⟩ := onRight geo dk rq (ra.order 2)
  obtain ⟨v', rj⟩ := onLeft geo dj rq (rg.order 4)
  have eq : v' = v := distinct_next R (rj.order 2)
    (Corner.rotate _ geo.triangular (Corner.rotate _ geo.triangular (rk.order 1)))
  subst v'
  have rh : RimAt R h ![r 0, r 1, r 2, r 3, r 4, r 5, r 6] :=
    (show r = ![r 0, r 1, r 2, r 3, r 4, r 5, r 6] from by funext i; fin_cases i <;> rfl) ▸ row
  exact ⟨_, assemble rh ru rq rp rs re rj rk ra rg dh four.1 six.1.1 dp ds de dj dk da dg, rfl⟩

end
end FourColor.Augment.Local.Port.Wheel.Parallel.Junction
