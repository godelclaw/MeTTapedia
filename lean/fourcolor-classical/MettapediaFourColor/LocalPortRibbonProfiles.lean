import MettapediaFourColor.LocalPortRibbonCommon
import MettapediaFourColor.LocalPortBinaryReturn

/-!
# A trapped class supplies both boundary orders and separates their triangle sums
-/
namespace FourColor.Augment.Local.Port.Vertex.Tally.Ribbon
open SimpleGraph Relation Mettapedia.GraphTheory.FourColor
open SimpleGraphDartRotation ExceptionalCoreOrientation ExceptionalOverlap
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
attribute [local instance] Classical.propDecidable

open Port.Dual Dual.Moment RimWord
open Crown (ink)
namespace Joint
variable {W : Type} {H : SimpleGraph W} {p q : W → Ink} {z : Fin 6 → W} {w : Word 6}
  {a : Ink} {i j : Fin 6} {kind left : Bool}

open Vertex.Binary Exchange.Star.Double Triad.Gram

/-- Both shapes actually occur in this class. Every choice of the
two full fields has independent boundary responses in the sum. -/
structure PairTest (H : SimpleGraph W) (z : Fin 6 → W) (p : W → Ink) : Prop where
  supply : ∀ k, ∃ q, Vertex.Route H p q ∧ q ∘ z = face k
  responses : ∀ q r, Vertex.Route H p q → Vertex.Route H p r →
    q ∘ z = face true → r ∘ z = face false → Separate H q r z ℤ
  excludes : ∀ q r, Vertex.Route H p q → Vertex.Route H p r →
    q ∘ z = face true → r ∘ z = face false →
    ∀ {A I J : Type} [AddCommGroup A] [Fintype I] [Fintype J]
      (h : I → Spot H) (s : I → A) (h' : J → Spot H) (s' : J → A),
      Match z (deposit h s) (deposit h' s') → Allows H z q h → ¬ Allows H z r h'

theorem faces [Finite W] (d : PlanarCuts H z) (ok : Vertex.Proper H p)
    (t : Binary.Trapped H z p) (k : Bool) :
    ∃ q, Vertex.Route H p q ∧ q ∘ z = face k := by
  cases k
  · obtain ⟨X,Y,h,f,x,y⟩ := t.start d ok
    have path := h.move ok f
    refine ⟨_,path.trans (Wheel.naming (route_proper ok path) 0 (ink 3) (ink 1)),?_⟩
    change Wheel.relabel _ _ _ ∘ pair (X ∘ z) (Y ∘ z) = _
    rw [x,y]
    decide +kernel
  obtain ⟨q,f,v⟩ := stagger d.divides ok d.rim t
  exact ⟨q,f,v⟩

theorem test [Finite W] (d : PlanarCuts H z) (ok : Vertex.Proper H p)
    (t : Binary.Trapped H z p) : PairTest H z p := by
  refine ⟨faces d ok t,?_,?_⟩
  · intro q r h k u v
    refine split d.divides d.rim (route_proper ok h) (route_proper ok k) u v ?_
    rintro a (i|i)
    · exact t _ (h.tail i)
    exact t _ (k.tail i)
  intro q r h k u v A I J _ _ _ f s g b same can can'
  have oq := route_proper ok h
  have or' := route_proper ok k
  obtain ⟨l,a,c,w,j,fill⟩ := attack d.divides d.rim oq or' u v f s g b can can' same
  rcases w with m|m
  · exact t _ ((h.trans (m.route oq)).tail j) fill
  exact t _ ((k.trans (m.route or')).tail j) fill

end Joint

end
end FourColor.Augment.Local.Port.Vertex.Tally.Ribbon
