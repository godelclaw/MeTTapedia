import MettapediaFourColor.LocalPortTollCrown
import MettapediaFourColor.LocalPortStairSupply
import MettapediaFourColor.LocalPortStripTipSupply
import MettapediaFourColor.LocalPortStripTurnSupply
import MettapediaFourColor.LocalPortStripHookSupply

/-!
# Two interlocking hexagons determine a capped strip
-/
namespace FourColor.Augment.Local.Straight.Surround.Toll
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open ExceptionalCoreOrientation ExceptionalCoreCollision ExceptionalOverlap
open Port.Dual.Moment Fin.NatCast
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
attribute [local instance] Classical.propDecidable

open Port.Wheel.Parallel Plate
variable {W : Type} [Finite W] {G : SimpleGraph W} [G.LocallyFinite] {R : Data G}
  {x y : W}

open BentStrip

structure Block (R : Data G) : Prop where
  short : ∀ {z}, Stair.frame.Chart R z → False
  tip : ∀ {z}, Tip.frame.Chart R z → False
  turn : ∀ {z}, Turn.frame.Chart R z → False
  hook : ∀ {z}, Hook.frame.Chart R z → False

theorem strip {r s : Fin 6 → W} (geo : WheelGeometricDomain.Data R) (closed : Block R)
    (dx : G.degree x = 6) (dy : G.degree y = 6)
    (a : RimAt R x r) (b : RimAt R y s) (h : r 0 = y) (k : s 0 = x) :
    ¬(atEdge G r 0).strip (atEdge G s 0) := by
  have ab : s 5 = r 1 := (meet_first geo.triangular a b h k).symm
  have ba : s 1 = r 5 := meet_first geo.triangular b a k h
  have row : RimAt R x ![r 2,r 3,r 4,r 5,y,r 1] := by
    have e : ![r 2,r 3,r 4,r 5,y,r 1] = fun i => r (i+2) := by
      funext i
      fin_cases i
      exacts [rfl,rfl,rfl,rfl,h.symm,rfl]
    rw [e]
    exact a.add _
  have row' : RimAt R y ![r 1,x,r 5,s 2,s 3,s 4] := by
    have e : ![r 1,x,r 5,s 2,s 3,s 4] = fun i => s (i+5) := by
      funext i
      fin_cases i
      exacts [ab.symm,k.symm,ba.symm,rfl,rfl,rfl]
    rw [e]
    exact b.add _
  rintro (⟨u,v,w,(⟨z,_⟩|⟨z,e,_⟩|⟨z,e,f,_⟩)⟩|⟨u,v,z,e,f,_⟩)
  · obtain ⟨_,chart,_⟩ := Stair.supply geo row row' (raw5 w) (raw6 v) dx (raw6 u) dy (raw5 z)
    exact closed.short chart
  · obtain ⟨_,chart,_⟩ := Tip.supply geo row row' (raw5 w) (raw6 v) dx (raw6 u) dy (raw6 e) (raw5 z)
    exact closed.tip chart
  · obtain ⟨_,chart,_⟩ := Turn.supply geo row row' (raw5 w) (raw6 v) dx (raw6 u) dy
      (raw6 f) (raw6 e) (raw5 z)
    exact closed.turn chart
  obtain ⟨_,chart,_⟩ := Hook.supply geo row row' (raw5 v) dx (raw6 u) dy
    (raw6 f) (raw6 e) (raw5 z)
  exact closed.hook chart

theorem line (geo : WheelGeometricDomain.Data R) (front : Block R) (back : Block (reflect R))
    (dx : G.degree x = 6) (dy : G.degree y = 6) (edge : G.Adj x y) :
    ¬traverses (read R x y) (read R y x) := by
  obtain ⟨r,a,h,p⟩ := rows geo dx edge
  obtain ⟨s,b,k,q⟩ := rows geo dy edge.symm
  have m := strip (reflect_geo geo) back dx dy (rev a 0) (rev b 0)
    (by simpa using h) (by simpa using k)
  have n := strip (reflect_geo geo) back dy dx (rev b 0) (rev a 0)
    (by simpa using k) (by simpa using h)
  rw [reversed,reversed] at m n
  rw [p,q]
  rintro (t|t|t|t)
  · exact strip geo front dx dy a b h k t
  · exact m t
  · exact strip geo front dy dx b a k h t
  exact n t

end

end FourColor.Augment.Local.Straight.Surround.Toll
