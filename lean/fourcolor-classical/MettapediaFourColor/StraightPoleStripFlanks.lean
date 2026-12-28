import MettapediaFourColor.StraightPoleStripGuards

/-!
# The two spokes flanking a bare mark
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

variable (h : StripGuards R) {s e : W}
include geo h

theorem strip_six (high : 7 ≤ G.degree a) (hp : BareFive G p)
    (za : G.Adj z a) (zp : G.Adj z p) (zx : G.Adj z x) (zy : G.Adj z y)
    (px : G.Adj p x) (xy : G.Adj x y) (ay : a ≠ y) (py : p ≠ y) : G.degree y = 6 := by
  have := h.sep.low high za zy ay
  have := geo.minimum_degree y
  have : G.degree y ≠ 5 := fun l => h.stop hp l py zp.symm px zx zy xy
  omega

theorem strip_left (high : 7 ≤ G.degree a) (hp : BareFive G p)
    (cp : G.Adj c p) (zp : G.Adj z p)
    (prev : Corner R a b c) (step : Corner R a c z) : G.degree b = 6 := by
  have dc := bare_hex geo h.cov hp.1 hp.2 cp.symm
  obtain ⟨q,x,y,b',row⟩ := read_six geo dc (Corner.rotate _ geo.triangular step)
  have tail : b' = b := corner_right_unique (show Corner R c a b' from row.order 5)
    (Corner.rotate _ geo.triangular (Corner.rotate _ geo.triangular prev))
  subst b'
  have head : q = p := by
    rcases geo.triangle_facial _ _ _ (row.spoke 1) zp cp.symm with f|f
    · have eq : a = p := corner_right_unique (row.order 0) f
      have := hp.1
      rw [eq] at high
      omega
    exact corner_left_unique (row.order 1) f
  subst q
  have dx := bare_hex geo h.cov hp.1 hp.2 (row.edge geo.triangular 2 : G.Adj p x)
  have dy := strip_six geo h high hp (row.spoke 0) cp (row.spoke 3) (row.spoke 4)
    (row.edge geo.triangular 2) (row.edge geo.triangular 3)
    (row.dist.ne (show (0 : Fin 6) ≠ 4 by decide)) (row.dist.ne (show (2 : Fin 6) ≠ 4 by decide))
  have : G.degree b ≠ 5 := fun f => h.across dc row 1 hp.1 dx dy f
  have bound : G.degree b ≤ 6 := h.sep.low high (row.spoke 0) (row.spoke 5 : G.Adj c b) prev.1.ne
  have := geo.minimum_degree b
  omega

theorem strip_right (high : 7 ≤ G.degree a) (hp : BareFive G p)
    (cp : G.Adj c p) (zp : G.Adj z p)
    (step : Corner R a c z) (next : Corner R a z t) :
    ∃ x y, RimAt R z ![x,p,c,a,t,y] ∧ G.degree x = 6 ∧ G.degree z = 6 ∧
      G.degree y = 6 ∧ G.degree t = 6 := by
  have dz := bare_hex geo h.cov hp.1 hp.2 zp.symm
  obtain ⟨y,x,q,c',row⟩ := read_six geo dz (Corner.rotate _ geo.triangular next)
  have edge : c' = c := corner_right_unique (show Corner R z a c' from row.order 5)
    (Corner.rotate _ geo.triangular (Corner.rotate _ geo.triangular step))
  subst c'
  have head : q = p := by
    rcases geo.triangle_facial _ _ _ (row.spoke 5) cp zp.symm with f|f
    · exact corner_right_unique (row.order 4) f
    have eq : a = p := corner_left_unique (row.order 5) f
    have := hp.1
    rw [eq] at high
    omega
  subst q
  have dx := bare_hex geo h.cov hp.1 hp.2 (row.edge geo.triangular 3 : G.Adj x p).symm
  have dy := strip_six geo h high hp (row.spoke 0) zp (row.spoke 3) (row.spoke 2)
    (row.edge geo.triangular 3).symm (row.edge geo.triangular 2).symm
    (row.dist.ne (show (0 : Fin 6) ≠ 2 by decide)) (row.dist.ne (show (4 : Fin 6) ≠ 2 by decide))
  have : G.degree t ≠ 5 := fun f => h.across dz row 0 f dy dx hp.1
  have bound : G.degree t ≤ 6 := h.sep.low high (row.spoke 0) (row.spoke 1 : G.Adj z t) next.2.1.ne
  have := geo.minimum_degree t
  have shift : (fun i : Fin 6 => (![a,t,y,x,p,c] : Fin 6 → W) (i+3)) = ![x,p,c,a,t,y] := by
    funext i; fin_cases i <;> rfl
  have r := row.add 3
  rw [shift] at r
  exact ⟨_,_,r,dx,dz,dy,by omega⟩

end
end FourColor.Augment.Local.Straight.Surround
