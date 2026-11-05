import MettapediaFourColor.PolygonHoleFilling
import MettapediaFourColor.TriangularFlipSeparation

/-!
# Polygon fillings preserve independent centres

No ear flip creates an edge at a vertex outside the filled star. After
the terminal filling, that vertex has the same degree and distinct
neighbours. This is the geometric transport needed to compose polygonal
holes with overlapping boundary rings.
-/

namespace FourColor.PolygonHole
open Mettapedia.GraphTheory.FourColor EulerianSphere TriangularFlip
open GoertzelV24FaceDualConnectedness
noncomputable section
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false

universe u v w
variable {V : Type u} {E : Type v}
  [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  {R : RotationSystem.{u, v, w} V E} {geometry : Geometry R} {hub : V}

theorem Program.outside (p : Program R geometry hub) (x : V) (different : x ≠ hub)
    (separate : ¬ (rotationPrimalGraph R).Adj hub x) :
    degree p.result x = degree R x ∧
    (SimpleAt R x → SimpleAt p.result x) ∧
    (∀ y, (rotationPrimalGraph p.result).Adj x y ↔ (rotationPrimalGraph R).Adj x y) ∧
    ¬ (rotationPrimalGraph p.result).Adj hub x := by
  induction p with
  | finish _ _ _ _ => exact ⟨rfl,id,fun _ => Iff.rfl,separate⟩
  | @ear R geometry hub d atHub simple large next ih =>
    let S := earMap R geometry d simple large
    have dx : x ≠ R.vertOf d := by simpa only [atHub] using different
    have sx : ¬ (rotationPrimalGraph R).Adj (R.vertOf d) x := by simpa only [atHub] using separate
    have still : ¬ (rotationPrimalGraph S).Adj hub x := by
      intro edge
      apply sx
      apply hub_edge_reflected R d geometry (supplied_corners R d geometry simple (by omega))
      change (rotationPrimalGraph S).Adj (R.vertOf d) x
      simpa only [atHub] using edge
    obtain ⟨count,distinct,edges,apart⟩ := ih different still
    refine ⟨?_,?_,?_,apart⟩
    · have step := outside_degree R d geometry
        (supplied_corners R d geometry simple (by omega)) x dx sx
      exact count.trans step
    · intro simpleX
      apply distinct
      exact outside_simple R d geometry
        (supplied_corners R d geometry simple (by omega)) x dx sx simpleX
    · intro y
      exact (edges y).trans (outside_adjacent R d geometry
        (supplied_corners R d geometry simple (by omega)) x dx sx y)

/-- Independent vertices keep their degree after the complete filling. -/
theorem Program.fill_outside_degree (p : Program R geometry hub) (x : p.Vertex)
    (separate : ¬ (rotationPrimalGraph R).Adj hub x.val) :
    degree p.fill x = degree R x.val := by
  have different : x.val ≠ hub := by
    have h : x.val ≠ p.result.vertOf p.root := x.property
    simpa only [p.root_hub] using h
  have facts := p.outside x.val different separate
  have apart : ¬ (rotationPrimalGraph p.result).Adj (p.result.vertOf p.root) x.val := by
    simpa only [p.root_hub] using facts.2.2.2
  exact (FanHoleStar.unaffected_degree p.result p.root p.sphere
    p.site.arity p.site.allowed p.site.boundary x apart).trans facts.1

theorem Program.fill_outside_adjacent (p : Program R geometry hub) (x y : p.Vertex)
    (separate : ¬ (rotationPrimalGraph R).Adj hub x.val) :
    (rotationPrimalGraph p.fill).Adj x y ↔ (rotationPrimalGraph R).Adj x.val y.val := by
  have different : x.val ≠ hub := by
    have h : x.val ≠ p.result.vertOf p.root := x.property
    simpa only [p.root_hub] using h
  have facts := p.outside x.val different separate
  have apart : ¬ (rotationPrimalGraph p.result).Adj (p.result.vertOf p.root) x.val := by
    simpa only [p.root_hub] using facts.2.2.2
  exact (FanHoleStar.unaffected_edge_iff p.result p.root p.sphere
    p.site.arity p.site.allowed p.site.boundary x apart y).trans (facts.2.2.1 y.val)

theorem Program.fill_outside_simple (p : Program R geometry hub) (x : p.Vertex)
    (separate : ¬ (rotationPrimalGraph R).Adj hub x.val) (simple : SimpleAt R x.val) :
    SimpleAt p.fill x := by
  have different : x.val ≠ hub := by
    have h : x.val ≠ p.result.vertOf p.root := x.property
    simpa only [p.root_hub] using h
  have facts := p.outside x.val different separate
  have apart : ¬ (rotationPrimalGraph p.result).Adj (p.result.vertOf p.root) x.val := by
    simpa only [p.root_hub] using facts.2.2.2
  have simple' := facts.2.1 simple
  intro a b ha hb same
  apply Subtype.ext
  have oa := FanHoleStar.unaffected_source p.result p.root p.sphere
    p.site.arity p.site.allowed p.site.boundary x apart a ha
  have ob := FanHoleStar.unaffected_source p.result p.root p.sphere
    p.site.arity p.site.allowed p.site.boundary x apart b hb
  have ta := FanHoleStar.unaffected_target p.result p.root p.sphere
    p.site.arity p.site.allowed p.site.boundary x apart a.val oa
  have tb := FanHoleStar.unaffected_target p.result p.root p.sphere
    p.site.arity p.site.allowed p.site.boundary x apart b.val ob
  have targets := congrArg Subtype.val same
  change FanHoleStar.label (n := 5) p.result p.root (p.result.vertOf (p.result.alpha a.val)) =
    FanHoleStar.label (n := 5) p.result p.root (p.result.vertOf (p.result.alpha b.val)) at targets
  rw [FanHoleStar.label_retained p.result p.root ⟨_,ta⟩,
    FanHoleStar.label_retained p.result p.root ⟨_,tb⟩] at targets
  exact simple' a.val b.val oa ob targets

end
end FourColor.PolygonHole
