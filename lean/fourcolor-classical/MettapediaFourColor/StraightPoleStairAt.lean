import MettapediaFourColor.StraightPoleMarkedSix

/-!
# Two consecutive end marks force the strip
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

variable {c d u : W}


open Port.Dual.Moment Port.Wheel.Parallel ExceptionalCoreCollision Fin.NatCast
include geo

theorem marked_row (high : 7 ≤ G.degree a) (hex : G.degree z = 6)
    (turn : Corner R z t a) (hp : BareFive G p) (zp : G.Adj z p)
    (tp : ¬G.Adj t p) (side : Corner R t z y) (yp : ¬G.Adj y p) :
    ∃ x c, RimAt R z ![x,p,c,a,t,y] := by
  obtain ⟨s,x,r,c,row⟩ := read_six geo hex turn
  have eq : s = y := Plate.distinct_next R (Corner.rotate _ geo.triangular
    (Corner.rotate _ geo.triangular (show Corner R z s t from row.order 1))) side
  subst s
  have off : ¬G.Adj a p := fun h => hp.2 ⟨_,h.symm,high⟩
  have tail : r = p := by
    obtain ⟨k,h⟩ := row.covers zp
    fin_cases k
    · have h' : a = p := h
      exact (by have := hp.1; rw [h'] at high; omega)
    · have h' : t = p := h
      exact (off (h' ▸ (row.edge geo.triangular 0 : G.Adj a t))).elim
    · have h' : y = p := h
      exact (tp (h' ▸ (row.edge geo.triangular 1 : G.Adj t y))).elim
    · have h' : x = p := h
      exact (yp (h' ▸ (row.edge geo.triangular 2 : G.Adj y x))).elim
    · exact h
    · have h' : c = p := h
      exact (off (h' ▸ (row.edge geo.triangular 5 : G.Adj c a).symm)).elim
  subst r
  have shift : (fun i : Fin 6 => (![a,t,y,x,p,c] : Fin 6 → W) (i+3)) = ![x,p,c,a,t,y] := by
    funext i; fin_cases i <;> rfl
  have r := row.add 3
  rw [shift] at r
  exact ⟨_,_,r⟩

theorem stair_at (cov : Covered G) (alone : ApartBare G) (high : 7 ≤ G.degree a)
    (turn : Corner R a z t) (l : LastSite G z t) (s : SingleSite G a t) :
    ∃ k : Fin 16 → W, Plate.Chart Stair.frame R k ∧ k 2 = z := by
  obtain ⟨p,hp,zp,tp⟩ := l
  obtain ⟨q,hq,tq,miss⟩ := s
  have dz := bare_hex geo cov hp.1 hp.2 zp.symm
  have dt := bare_hex geo cov hq.1 hq.2 tq.symm
  have left := Corner.rotate _ geo.triangular turn
  obtain ⟨y,e,f,b⟩ := singleton_row geo high dt (Corner.rotate _ geo.triangular left) hq tq miss
  have yq : G.Adj y q := (b.edge geo.triangular 5).symm
  have n : p ≠ q := by rintro rfl; contradiction
  have yp : ¬G.Adj y p := fun h => alone ⟨hp,hq,n,y,h.symm,yq.symm⟩
  obtain ⟨x,c,u⟩ := marked_row geo high dz left hp zp tp (b.order 0) yp
  exact Stair.supply geo u b hp.1 (bare_hex geo cov hp.1 hp.2 (u.edge geo.triangular 0).symm)
    dz (bare_hex geo cov hq.1 hq.2 yq.symm) dt hq.1

end
end FourColor.Augment.Local.Straight.Surround
