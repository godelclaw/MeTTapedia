import MettapediaFourColor.GeometricExteriorField

/-!
# A corner exchange supplied without an input colouring

The retained disk obtains its complete field from native geometry. A
connected deleted region then supplies an actual triangular corner and
an alternate colour requiring at most two independent releases. Every
exterior edge survives the resulting recolouring. No interior extension
or strict elimination is asserted.
-/
namespace FourColor.GeometricExteriorCorner

open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open GeometricExteriorField BoundaryCornerExchange

noncomputable section
attribute [local instance] Classical.propDecidable
attribute [-instance]
  GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype
set_option backward.isDefEq.respectTransparency false

variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
  (rotation : Data G) (region : Finset V)
  (outer : (G.induce ((regionᶜ : Finset V) : Set V)).Dart)

theorem corner (sphere : SphericalSixStarSupply.Sphere G rotation)
    (degrees : ∀ v, G.degree v = 5 ∨ G.degree v = 6)
    (defects : ∀ v, G.degree v = 5 → v ∈ region)
    (disk : DiskExterior G rotation regionᶜ outer)
    (inside : (G.induce (region : Set V)).Connected)
    (two : 2 ≤ region.card) :
    ∃ c : V → Fin 3,
      (∀ x ∉ region, ∀ y ∉ region, G.Adj x y → c x ≠ c y) ∧
      ∃ v ∉ region, ∃ a : Fin 3, a ≠ c v ∧
        (cut G (region : Set V) c v a).card ≤ 2 := by
  have even : ∀ v ∈ regionᶜ, Even (G.degree v) := by
    intro v kept
    have absent : v ∉ region := Finset.mem_compl.mp kept
    rcases degrees v with five | six
    · exact (absent (defects v five)).elim
    · rw [six]
      decide
  obtain ⟨c,proper⟩ := ambient_field G rotation regionᶜ outer sphere disk even
  have valid : ∀ x ∉ region, ∀ y ∉ region, G.Adj x y → c x ≠ c y :=
    fun x hx y hy edge => proper x (Finset.mem_compl.mpr hx)
      y (Finset.mem_compl.mpr hy) edge
  have outside : ∃ v, v ∉ region := ⟨outer.fst.val,Finset.mem_compl.mp outer.fst.property⟩
  exact ⟨c,valid,BoundaryCornerSupply.spherical_corner G rotation sphere degrees
    region inside two outside c valid⟩

/-- The full shared exterior field, its actual release set and every
unchanged colour are retained in one witness. -/
theorem exchange (sphere : SphericalSixStarSupply.Sphere G rotation)
    (degrees : ∀ v, G.degree v = 5 ∨ G.degree v = 6)
    (defects : ∀ v, G.degree v = 5 → v ∈ region)
    (disk : DiskExterior G rotation regionᶜ outer)
    (inside : (G.induce (region : Set V)).Connected)
    (two : 2 ≤ region.card) :
    ∃ c : V → Fin 3, ∃ v ∉ region, ∃ a : Fin 3,
      a ≠ c v ∧ (cut G (region : Set V) c v a).card ≤ 2 ∧
      (∀ x ∈ cut G (region : Set V) c v a,
        ∀ y ∈ cut G (region : Set V) c v a, ¬ G.Adj x y) ∧
      (∀ x ∉ region, ∀ y ∉ region, G.Adj x y →
        field G (region : Set V) c v a x ≠ field G (region : Set V) c v a y) ∧
      (∀ x, x ≠ v → x ∉ cut G (region : Set V) c v a →
        field G (region : Set V) c v a x = (c x).castSucc) := by
  obtain ⟨c,proper,v,outside,a,different,small⟩ :=
    corner G rotation region outer sphere degrees defects disk inside two
  exact ⟨c,v,outside,a,different,small,
    independent G (region : Set V) c v proper a,
    BoundaryCornerExchange.proper G (region : Set V) c v proper a,
    fun _ different kept => unchanged G (region : Set V) c v a different kept⟩

end
end FourColor.GeometricExteriorCorner
