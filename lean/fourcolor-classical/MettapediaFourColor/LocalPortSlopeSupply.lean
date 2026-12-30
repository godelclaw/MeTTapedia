import MettapediaFourColor.LocalPortSlopeChain

/-!
# Four consecutive positions of a pentagonal rim
-/
namespace FourColor.Augment.Local.Port.Dual.Moment.Slope
open SimpleGraph Mettapedia.GraphTheory.FourColor RimWord PlanarCuts PlanarCuts.Measure
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
noncomputable section

open SimpleGraphDartRotation ExceptionalCoreOrientation ExceptionalCoreCollision
open ExceptionalOverlap Fin.NatCast
attribute [local instance] Classical.propDecidable
variable {V : Type} {G : SimpleGraph V} {R : Data G}
  {x y h r s : V} {b : Fin 7 → V}

open Triple (dart rate Lead Blocked)
variable [G.LocallyFinite] {S : V → Prop} {j u : V}

/-- Read u, j, h, x consecutively around y. No degree condition on u
or on the remaining neighbour of y. -/
structure Run (R : Data G) (x y h j u : V) : Prop where
  left : G.degree x = 5
  middle : G.degree y = 5
  first : G.degree h = 6
  second : G.degree j = 6
  xh : Corner R y x h
  hj : Corner R y h j
  ju : Corner R y j u

theorem Run.chart [Finite V] (f : Run R x y h j u) (geo : WheelGeometricDomain.Data R) :
    ∃ b r s, Rows R x y h b r s ∧ b 4 = j ∧ b 3 = u := by
  obtain ⟨z, row, i, k⟩ := RimAt.start geo f.first
    (Corner.rotate _ geo.triangular (Corner.rotate _ geo.triangular f.xh))
  obtain ⟨b, core, _⟩ := Triangle.glue geo row (i.symm ▸ f.left) (k.symm ▸ f.middle)
  rw [i, k] at core
  have b4 : b 4 = j := corner_right_unique (core.b'.order 4) f.hj
  have c : Corner R y (b 4) (b 3) := core.b'.order 3
  rw [b4] at c
  obtain ⟨r, s, rows⟩ := grow geo core (b4.symm ▸ f.second)
  exact ⟨b, r, s, rows, b4, corner_right_unique c f.ju⟩

theorem Run.out [Finite V] (f : Run R x y h j u) (geo : WheelGeometricDomain.Data R)
    (sx : S x) (sy : S y) (sh : S h) (sj : S j) :
    Step R S (dart f.hj.1.symm) (dart (Corner.rotate _ geo.triangular f.ju).1) := by
  obtain ⟨b, r, s, rows, rfl, rfl⟩ := f.chart geo
  exact .along rows sx sy sh sj (.refl _) (.refl _)

abbrev five (x y h j u i : V) := i = x ∨ i = y ∨ i = h ∨ i = j ∨ i = u

/-- Two hexagons between two fives cost more than the starting count.
Closing through the last five would return to the original count. -/
theorem Run.loop [Finite V] (f : Run R x y h j u) (geo : WheelGeometricDomain.Data R)
    (stop : G.degree u = 5) :
    Step R (five x y h j u) (dart f.hj.1.symm) (dart f.hj.1.symm) := by
  have sy : five x y h j u y := .inr (.inl rfl)
  have su : five x y h j u u := .inr (.inr (.inr (.inr rfl)))
  obtain ⟨b, r, s, rows, rfl, rfl⟩ := f.chart geo
  refine .along rows (.inl rfl) sy (.inr (.inr (.inl rfl)))
    (.inr (.inr (.inr (.inl rfl)))) (.refl _) ?_
  have edge := (Corner.rotate _ geo.triangular f.ju).1
  exact .trans (.flip (dart edge)) (.trans (.five su stop edge.symm f.ju.2.1.symm)
    (.trans (.flip _) (.trans (.five sy f.middle f.ju.2.1 f.hj.1) (.flip _))))

theorem Run.repair [Finite V] {p : V → Ink} (f : Run R x y h j u) (stop : G.degree u = 5)
    (cuts : Disks R) (atlas : Triple.Atlas R) (start : Defect G h y p) :
    ∃ q, Vertex.Route (erase G (five x y h j u)) p q ∧ Vertex.Proper G q :=
  (f.loop atlas.geo stop).repair cuts atlas start


end
end FourColor.Augment.Local.Port.Dual.Moment.Slope
