import MettapediaFourColor.StraightPoleStripFlanks

/-!
# A bare mark reserves five consecutive rim positions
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

variable (h : StripSite R a) {s e : W}
include geo h

/-- A bare pentagon meets the rim edge with the given endpoints. -/
def BareMark (G : SimpleGraph W) [G.LocallyFinite] (c z : W) :=
  ∃ p, BareFive G p ∧ G.Adj c p ∧ G.Adj z p

omit h in
theorem strip_branch
    (short : ∀ {k}, Plate.Chart Stair.frame R k → False)
    (tip : ∀ {k}, Plate.Chart Tip.frame R k → False)
    (turn : ∀ {k}, Plate.Chart Turn.frame R k → False)
    (free : ¬JointAt G t) (small : G.degree e ≤ 6) (high : 7 ≤ G.degree a) (hp : BareFive G p)
    (row : RimAt R z ![x, p, c, a, t, y]) (dx : G.degree x = 6) (dz : G.degree z = 6)
    (dy : G.degree y = 6) (dt : G.degree t = 6)
    (step : Corner R a z t) (next : Corner R a t e) :
    G.degree e = 6 ∧ ¬BareMark G t e := by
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
  have ds : G.degree s = 6 := by
    have low : G.degree s ≤ 6 := low_at free high (b.spoke 1) (b.spoke 4)
      (b.dist.ne (show (1 : Fin 6) ≠ 4 by decide))
    have := geo.minimum_degree s
    by_contra n
    obtain ⟨_,chart,_⟩ := Stair.supply geo row bt hp.1 dx dz dy dt (by omega)
    exact short chart
  have dr : G.degree r = 6 := by
    have low : G.degree r ≤ 6 := low_at free high (b.spoke 1) (b.spoke 3)
      (b.dist.ne (show (1 : Fin 6) ≠ 3 by decide))
    have := geo.minimum_degree r
    by_contra n
    obtain ⟨_,chart,_⟩ := Tip.supply geo row bt hp.1 dx dz dy dt ds (by omega)
    exact tip chart
  constructor
  · have := geo.minimum_degree e
    by_contra n
    obtain ⟨_,chart,_⟩ := Turn.supply geo row bt hp.1 dx dz dy dt ds dr (by omega)
    exact turn chart
  rintro ⟨q,hq,tq,eq⟩
  have := hq.1
  rcases geo.triangle_facial _ _ _ (b.spoke 2) eq tq.symm with f|f
  · have same : a = q := corner_right_unique (b.order 1) f
    rw [same] at high
    omega
  have same : r = q := corner_left_unique (b.order 2) f
  rw [same] at dr
  omega

theorem strip_continue (high : 7 ≤ G.degree a) (hp : BareFive G p)
    (row : RimAt R z ![x, p, c, a, t, y]) (dx : G.degree x = 6) (dz : G.degree z = 6)
    (dy : G.degree y = 6) (dt : G.degree t = 6)
    (step : Corner R a z t) (next : Corner R a t e) :
    G.degree e = 6 ∧ ¬BareMark G t e :=
  strip_branch geo h.short h.tip h.turn (h.sep.not_joint high step.2.1.symm)
    (le_of_not_gt (fun l => h.sep.lone geo high ⟨e,next.2.1,l⟩))
    high hp row dx dz dy dt step next

theorem strip_reservation_at (high : 7 ≤ G.degree a) (mark : BareMark G c z)
    (prev : Corner R a b c) (step : Corner R a c z)
    (next : Corner R a z t) (last : Corner R a t e) :
    G.degree b = 6 ∧ G.degree c = 6 ∧ G.degree z = 6 ∧ G.degree t = 6 ∧
    G.degree e = 6 ∧ ¬BareMark G z t ∧ ¬BareMark G t e := by
  obtain ⟨p,hp,cp,zp⟩ := mark
  obtain ⟨x,y,row,dx,dz,dy,dt⟩ := strip_right geo h high hp cp zp step next
  obtain ⟨de,far⟩ := strip_continue geo h high hp row dx dz dy dt next last
  refine ⟨strip_left geo h high hp cp zp prev step,bare_hex geo h.cov hp.1 hp.2 cp.symm,
    dz,dt,de,?_,far⟩
  rintro ⟨q,hq,zq,tq⟩
  have ne : p ≠ q := by
    rintro rfl
    exact row.no_chord geo 4 1 (by decide) (by decide) tq
  exact h.alone ⟨hp,hq,ne,z,zp.symm,zq.symm⟩

omit h in
theorem strip_reservation (guards : StripGuards R) (high : 7 ≤ G.degree a) (mark : BareMark G c z)
    (prev : Corner R a b c) (step : Corner R a c z)
    (next : Corner R a z t) (last : Corner R a t e) :
    G.degree b = 6 ∧ G.degree c = 6 ∧ G.degree z = 6 ∧ G.degree t = 6 ∧
    G.degree e = 6 ∧ ¬BareMark G z t ∧ ¬BareMark G t e :=
  strip_reservation_at geo (guards.site a) high mark prev step next last

end
end FourColor.Augment.Local.Straight.Surround
