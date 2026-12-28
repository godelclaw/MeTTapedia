import MettapediaFourColor.StraightPoleStripRules

/-!
# A strip with a single contact cannot turn into a nearby pentagon
-/
namespace FourColor.Augment.Local.Straight.Surround
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open ExceptionalCoreOrientation ExceptionalOverlap EvenWheelBoundaryReading
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
variable {W : Type} {G : SimpleGraph W} [G.LocallyFinite] {R : Data G}
  {x y : W}

variable [Fintype W] (geo : WheelGeometricDomain.Data R) {v w p q r : W}

open Port.Height.Flood

attribute [local instance] Classical.propDecidable

variable {a b z t : W}

variable {c u : W}


open Port.Wheel Parallel Ternary

open Port.Dual.Moment ExceptionalCoreCollision BentStrip Fin.NatCast

variable {s e : W}

variable (h : HookRule R) (sep : SoloAt G a)
include geo h sep

omit sep in
theorem hook_turn_free (free : ¬JointAt G t) (high : 7 ≤ G.degree a) (hp : BareFive G p)
    (row : RimAt R z ![p, x, c, a, t, y]) (dz : G.degree z = 6)
    (dy : G.degree y = 6) (dt : G.degree t = 6) (de : G.degree e = 5)
    (step : Corner R a z t) (next : Corner R a t e) : False := by
  obtain ⟨e',r,s,y',b⟩ := read_six geo dt
    (Corner.rotate _ geo.triangular (Corner.rotate _ geo.triangular step))
  have p1 : e' = e := corner_left_unique (show Corner R t e' a from b.order 1)
    (Corner.rotate _ geo.triangular next)
  subst e'
  have p2 : y' = y := corner_right_unique (show Corner R t z y' from b.order 5)
    (Corner.rotate _ geo.triangular (Corner.rotate _ geo.triangular
      (show Corner R z y t from row.order 4)))
  subst y'
  have shift : (fun i : Fin 6 => (![z,a,e,r,s,y] : Fin 6 → W) (i+5)) = ![y,z,a,e,r,s] := by
    funext i; fin_cases i <;> rfl
  have bt := b.add 5
  rw [shift] at bt
  obtain ⟨_,i,j,_,ry⟩ := Hook.heads geo row bt hp.1 dy
  have ds : G.degree s = 6 := by
    have low : G.degree s ≤ 6 := low_at free high (b.spoke 1) (b.spoke 4)
      (b.dist.ne (show (1 : Fin 6) ≠ 4 by decide))
    have := geo.minimum_degree s
    by_contra n
    exact h.across dy ry hp.1 dz dt (by change G.degree s = 5; omega)
  obtain ⟨g,u,rs⟩ := Hook.shoulder geo bt ry ds
  have dr : G.degree r = 6 := by
    have low : G.degree r ≤ 6 := low_at free high (b.spoke 1) (b.spoke 3)
      (b.dist.ne (show (1 : Fin 6) ≠ 3 by decide))
    have := geo.minimum_degree r
    by_contra n
    have Y := Hook.reverse_six ry 1
    have S := Hook.reverse_six rs 1
    have ey : (fun k : Fin 6 => (![p,z,t,s,i,j] : Fin 6 → W) (1-k)) = ![z,p,j,i,s,t] := by
      funext k; fin_cases k <;> rfl
    have es : (fun k : Fin 6 => (![y,t,r,g,u,i] : Fin 6 → W) (1-k)) = ![t,y,i,u,g,r] := by
      funext k; fin_cases k <;> rfl
    rw [ey] at Y
    rw [es] at S
    obtain ⟨_,chart,_⟩ := Stair.supply (Plate.reflect_geo geo) Y S hp.1 dz dy dt ds (by omega)
    exact h.backShort chart
  obtain ⟨_,chart,_⟩ := Hook.supply geo row bt hp.1 dz dy dt ds dr de
  exact h.hook chart

theorem hook_turn (high : 7 ≤ G.degree a) (hp : BareFive G p)
    (row : RimAt R z ![p, x, c, a, t, y]) (dz : G.degree z = 6)
    (dy : G.degree y = 6) (dt : G.degree t = 6) (de : G.degree e = 5)
    (step : Corner R a z t) (next : Corner R a t e) : False :=
  hook_turn_free geo h (sep.not_joint high step.2.1.symm) high hp row dz dy dt de step next

end
end FourColor.Augment.Local.Straight.Surround
