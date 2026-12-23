import MettapediaFourColor.LocalPortPeel
import MettapediaFourColor.LocalPortStripe
import MettapediaFourColor.SingleClusterCarrier
import MettapediaFourColor.QuotientDartColoring

/-!
# One smaller carrier for a freely chosen second layer

A colour at the contracted vertex fixes all selected boundary
positions at once and is forbidden at the other positions. The
restriction to exterior edges is a single proper colouring. No
condition on the colours of nonincident exterior vertices is needed.
-/
namespace FourColor.Augment.Local.Port.Wheel
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open ExceptionalCoreOrientation ExceptionalOverlap RotationStarArc
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
variable {V : Type*} {G : SimpleGraph V} {A : Set V} {x y : V}
open PhysicalKempeBoundary SingleClusterQuotient

theorem crossing_edge (con : G.Connected) (inside : x ∈ A)
    (out : (Aᶜ : Set V).Nonempty) : ∃ v ∈ A, ∃ w ∉ A, G.Adj v w := by
  obtain ⟨y,hy⟩ := out
  by_contra! h
  have stay (a b) (p : G.Walk a b) (s : a ∈ A) : b ∈ A := by
    induction p with
    | nil => exact s
    | @cons a v b e _ ih =>
      exact ih (Classical.byContradiction fun t => h a s v t e)
  obtain ⟨p⟩ := con.preconnected x y
  exact hy (stay x y p inside)

/-- Colourability required of the smaller quotient, before invoking
any particular induction principle. -/
def Supply (G : SimpleGraph V) (x : V) :=
  ∀ S : Set V, Layer G x S →
    Nonempty ((SingleClusterQuotient.source (core G x ∪ S) G).Coloring Color)

structure Paint (G : SimpleGraph V) (x : V) (S : Set V) (p : V → Ink) (a : Ink) : Prop where
  proper : ∀ v w, v ∉ core G x → w ∉ core G x → G.Adj v w → p v ≠ p w
  chosen : ∀ v ∈ S, p v = a
  other : ∀ v ∉ S, v ∉ core G x → (∃ w, G.Adj x w ∧ G.Adj w v) → p v ≠ a

theorem Supply.paint (h : Supply G x) {S : Set V} (s : Layer G x S) :
    ∃ p a, Paint G x S p a := by
  let K := core G x ∪ S
  obtain ⟨C⟩ := h S s
  let p := fun v => palette (C (quotient K v))
  have edge {v w} (e : G.Adj v w) (live : v ∉ K) : p v ≠ p w := by
    have ne : quotient K v ≠ quotient K w := fun eq =>
      ((quotient_eq K).mp eq).elim e.ne (fun z => live z.1)
    exact palette.injective.ne (C.valid (map_adj_apply' e ne))
  refine ⟨p,palette (C none),?_,?_,?_⟩
  · intro v w hv hw e
    by_cases t : v ∈ S
    · exact (edge e.symm (not_or.mpr ⟨hw,fun h => s.independent v t w h e⟩)).symm
    exact edge e (not_or.mpr ⟨hv,t⟩)
  · intro v hv
    exact congrArg (fun y => palette (C y)) (quotient_inside K (.inr hv))
  rintro v t hv ⟨w,e,f⟩
  have eq : p w = palette (C none) :=
    congrArg (fun y => palette (C y)) (quotient_inside K (.inl (.inr e)))
  rw [← eq]
  exact edge f.symm (not_or.mpr ⟨hv,t⟩)

section Carrier
variable [Fintype V] [DecidableEq V] [DecidableRel G.Adj] [G.LocallyFinite]
  {R : Data G}
  (geo : WheelGeometricDomain.Data R) (sphere : SphericalSixStarSupply.Sphere G R)
  {S : Set V} (s : Layer G x S)
open SingleClusterCarrier

include sphere geo s in
theorem smaller :
    Hypermap.PlanarBridgelessPlainPrecubic
      (carrier R geo.triangular (core G x ∪ S)).dual ∧
    Nat.card (SingleClusterCarrier.Dart (G := G) (core G x ∪ S)) < Nat.card G.Dart ∧
    (Hypermap.FourColorable (carrier R geo.triangular (core G x ∪ S)).dual →
      Nonempty ((SingleClusterQuotient.source (core G x ∪ S) G).Coloring Color)) := by
  let K := core G x ∪ S
  have out := s.outside geo sphere.connected
  have between := crossing_edge sphere.connected
    (show x ∈ K from .inl (.inl rfl)) (Set.nonempty_coe_sort.mp out.nonempty)
  have faithful := planar_and_faithful R geo.triangular sphere K s.inside out between
  refine ⟨⟨⟨⟨(Hypermap.planar_dual _).mpr faithful.1,
    (Hypermap.bridgeless_dual _).mpr (QuotientDartGeometry.loopless _ _ _)⟩,
      (Hypermap.plain_dual _).mpr (QuotientDartGeometry.plain _ _ _)⟩,
        QuotientDartGeometry.dual_precubic _ _ _⟩,?_,?_⟩
  · obtain ⟨y,e⟩ := (G.degree_pos_iff_exists_adj x).mp
      (lt_of_lt_of_le (by decide : 0 < 5) (geo.minimum_degree x))
    exact QuotientDartGeometry.strict_darts (quotient K) ⟨(x,y),e⟩
      ((quotient_inside K (.inl (.inl rfl))).trans (quotient_inside K (.inl (.inr e))).symm)
  rintro ⟨k,proper⟩
  exact ⟨QuotientDartColoring.coloring R geo.triangular (quotient K)
    (label_surjective R sphere K between) (fun u v h => (faithful.2 u v).mpr h) k
    ((Hypermap.coloring_dual_iff k).mp proper)⟩

end Carrier
end
end FourColor.Augment.Local.Port.Wheel
