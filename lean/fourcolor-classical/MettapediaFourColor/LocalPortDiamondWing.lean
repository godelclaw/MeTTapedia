import MettapediaFourColor.LocalPortDiamondRise

/-!
# Recovering an oriented comparison from undirected incidences
-/
namespace FourColor.Augment.Local.Port.Dual.Moment
open SimpleGraph Mettapedia.GraphTheory.FourColor RimWord
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096

namespace Diamond

open SimpleGraphDartRotation ExceptionalCoreOrientation ExceptionalCoreCollision
open ExceptionalOverlap Fin.NatCast
variable {W : Type} {G : SimpleGraph W} {R : Data G}
  {x y h t : W} {b : Fin 8 → W} {p q : W → Ink}
variable [G.LocallyFinite] {S : W → Prop} {P : (W → Ink) → Prop}
  {r : Fin 6 → W}
variable {s : W}

/-- The two triangles incident to ht have tips x,y. Along one
side a hexagon s touches y and another pentagon. It may be t. -/
structure Wing (G : SimpleGraph W) [G.LocallyFinite] (S : W → Prop)
    (x y h t s : W) : Prop where
  free : S x ∧ S y ∧ S h ∧ S t
  degrees : G.degree x = 5 ∧ G.degree y = 5 ∧ G.degree h = 6 ∧ G.degree t = 6
  middle : G.Adj h t
  first : G.Adj h x ∧ G.Adj t x
  last : G.Adj h y ∧ G.Adj t y
  diff : x ≠ y
  cap : Cap G S s y
  join : G.Adj s h ∧ G.Adj y s

variable [Finite W] (geo : WheelGeometricDomain.Data R)
include geo

theorem orient (a : G.degree h = 6) (ne : x ≠ y) (hy : G.Adj h y)
    (ty : G.Adj t y) (c : Corner R h t x) :
    ∃ r : Fin 6 → W, RimAt R h r ∧ r 0 = x ∧ r 1 = t ∧ r 2 = y := by
  obtain ⟨r,row,u,v⟩ := RimAt.start geo a c
  refine ⟨r,row,u,v,?_⟩
  have corner : Corner R h (r 2) t := v ▸ (row.order 1 : Corner R h (r 2) (r 1))
  rcases geo.triangle_facial h t y c.1 ty hy.symm with f|f
  · exact (ne (corner_right_unique c f)).elim
  exact corner_left_unique corner f

theorem Wing.rise (w : Wing G S x y h t s) :
    Rise R S (Triple.dart w.first.1) (Triple.dart w.last.1) := by
  obtain ⟨sx,sy,sh,st⟩ := w.free
  obtain ⟨dx,dy,dh,dt⟩ := w.degrees
  have shs := w.join.1
  have ys := w.join.2
  rcases geo.triangle_facial h t x w.middle w.first.2 w.first.1.symm with c|c
  · obtain ⟨z,row,a,b,e⟩ := orient geo dh w.diff w.last.1 w.last.2 c
    have l : Site R S h z := ⟨row,sh,a.symm ▸ sx,b.symm ▸ st,e.symm ▸ sy,
      a.symm ▸ dx,b.symm ▸ dt,e.symm ▸ dy⟩
    by_cases ne : s = t
    · have g := Rise.spine (k := 2) l (by decide) (by rw [b,e,← ne]; exact w.cap)
      change Rise R S (l.wire 0) (l.wire 2) at g
      simpa only [Site.wire,Triple.dart,a,e] using g
    have d : z 3 = s := by
      have g : Corner R h (z 3) y := e ▸ (row.order 2 : Corner R h (z 3) (z 2))
      rcases geo.triangle_facial h y s w.last.1 ys shs with f|f
      · have u : Corner R h y t := by rw [← e,← b]; exact row.order 1
        exact (ne (corner_right_unique f u)).elim
      exact corner_left_unique g f
    have g := Rise.right l (by rw [d,e]; exact w.cap)
    simpa only [Site.wire,Triple.dart,a,e] using g
  have c' : Corner R h t y := by
    rcases geo.triangle_facial h t y w.middle w.last.2 w.last.1.symm with f|f
    · exact f
    exact (w.diff (corner_left_unique c f)).elim
  obtain ⟨z,row,a,b,e⟩ := orient geo dh w.diff.symm w.first.1 w.first.2 c'
  have l : Site R S h z := ⟨row,sh,a.symm ▸ sy,b.symm ▸ st,e.symm ▸ sx,
    a.symm ▸ dy,b.symm ▸ dt,e.symm ▸ dx⟩
  by_cases ne : s = t
  · have g := Rise.spine (k := 0) l (by decide) (by rw [b,a,← ne]; exact w.cap)
    change Rise R S (l.wire 2) (l.wire 0) at g
    simpa only [Site.wire,Triple.dart,a,e] using g
  have d : z 5 = s := by
    have g : Corner R h y (z 5) := a ▸ (row.order 5 : Corner R h (z 0) (z 5))
    rcases geo.triangle_facial h y s w.last.1 ys shs with f|f
    · exact corner_right_unique g f
    exact (ne (corner_left_unique f c')).elim
  have g := Rise.left l (by rw [d,a]; exact w.cap)
  simpa only [Site.wire,Triple.dart,e,a] using g

end Diamond

end
end FourColor.Augment.Local.Port.Dual.Moment
