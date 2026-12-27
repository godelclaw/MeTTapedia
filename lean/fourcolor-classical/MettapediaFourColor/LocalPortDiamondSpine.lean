import MettapediaFourColor.LocalPortDiamondPair

/-!
# The common edge cannot have another pentagon beside its tip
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
variable {v : W}

theorem Seam.sum [Fintype W] [DecidableEq W] (atlas : Atlas R)
    (w : Seam G S x y h t) (d : Triple.Blocked R S P) :
    count P G h t = 2 * (count P G h x + count P G h y) := by
  obtain ⟨sx,sy,sh,st⟩ := w.free
  obtain ⟨dx,dy,dh,dt⟩ := w.degrees
  have geo := atlas.basic.geo
  rcases geo.triangle_facial h t x w.middle w.first.2 w.first.1.symm with c|c
  · obtain ⟨z,row,a,b,e⟩ := orient geo dh w.diff w.last.1 w.last.2 c
    have l : Site R S h z := ⟨row,sh,a.symm ▸ sx,b.symm ▸ st,e.symm ▸ sy,
      a.symm ▸ dx,b.symm ▸ dt,e.symm ▸ dy⟩
    simpa only [a,b,e] using (l.identity atlas d).1
  have c' : Corner R h t y := by
    rcases geo.triangle_facial h t y w.middle w.last.2 w.last.1.symm with f|f
    · exact f
    exact (w.diff (corner_left_unique c f)).elim
  obtain ⟨z,row,a,b,e⟩ := orient geo dh w.diff.symm w.first.1 w.first.2 c'
  have l : Site R S h z := ⟨row,sh,a.symm ▸ sy,b.symm ▸ st,e.symm ▸ sx,
    a.symm ▸ dy,b.symm ▸ dt,e.symm ▸ dx⟩
  rw [add_comm]
  simpa only [a,b,e] using (l.identity atlas d).1

theorem Seam.block_cap [Finite W] (atlas : Atlas R)
    (w : Seam G S x y h t) (adj : G.Adj t v) (endpt : G.Adj y v)
    (free : S v) (five : G.degree v = 5) (op : Defect G h x p) :
    ∃ q, Vertex.Route (erase G S) p q ∧ Vertex.Proper G q := by
  classical
  let _ := Fintype.ofFinite W
  let P := Vertex.Route (erase G S) p
  by_contra no
  have d : Triple.Blocked R S P :=
    ⟨atlas.basic,Stable.orbit _ _,fun q h g => no ⟨q,h,g⟩⟩
  have cap : Cap G S t y :=
    ⟨w.free.2.2.2,w.degrees.2.2.2,v,free,five,adj,endpt⟩
  have b := cap.bound d w.free.2.1 w.degrees.2.1 w.degrees.2.2.1
    w.middle.symm w.last.1.symm w.last.2.symm
  have a := w.sum atlas d
  have pos : 0 < count P G h x := counted.mpr ⟨_,op,.refl⟩
  omega

end Diamond

end
end FourColor.Augment.Local.Port.Dual.Moment
