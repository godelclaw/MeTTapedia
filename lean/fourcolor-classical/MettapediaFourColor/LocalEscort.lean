import MettapediaFourColor.LocalEscortTarget
import MettapediaFourColor.LocalSixSharp

/-!
# Thirty edits suffice for strict completion from every bare maximum cut

The Tait colouring is a hypothesis in the forward construction.
On the reverse implication the terminal state supplies the colouring.
The edited edges need not be close together.
-/
namespace FourColor.Augment.Local.Escort
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
variable {V : Type} {G M N A B D H : SimpleGraph V} {p q : V → F2} {x y : V}
open GoertzelV24TwoEdgeCutMinimality SimpleGraphDartRotation
open GoertzelV24SimpleGraphFaceDualConnectedness GoertzelV24CubicSmallBoundaryCycle

variable [Fintype V] [DecidableRel G.Adj]

theorem sparse (g : Geometry G) (a : State G M p)
    (few : 10 * size M ≤ 3 * Fintype.card V) :
    (∃ b : Actual G, StrictPath (Width 30) (now a) b ∧ ∀ x, ¬Free b.val.1 x) ↔
      TaitColorable G := by
  constructor
  · rintro ⟨b,_,h⟩
    exact Augment.terminal (hasCubicIncidentEdgeTriples_of_degree_eq_three g.cubic) b.property h
  intro t
  obtain ⟨N,q,n,e,d⟩ := target g t a.sub few
  obtain ⟨b,w,r⟩ := follow g a e n d
  refine ⟨b,w,?_⟩
  rw [r]
  exact fun i f => (n.hit i).elim fun _ h => f _ h

theorem peak_iff (g : Geometry G) (c : Peak G p) :
    (∃ b : Actual G, StrictPath (Width 30) (now (base (c.stable g))) b ∧
      ∀ x, ¬Free b.val.1 x) ↔ TaitColorable G :=
  sparse g _ (Density.four_fifths g c)

/-- The normalized spherical domain, including the neutral and any
buffered interpretation, with no bound on the number of moves. -/
theorem strict_spherical [DecidableEq V] (D : Data G)
    (sphere : BridgelessSphericalCubicMapData D.toRotationSystem)
    (internal : CubicDualInternallySixConnected G)
    (bound : 20 ≤ Fintype.card V) (t : TaitColorable G)
    (a : Actual G) (h : Peak G a.val.2) (bare : a.val.1 = req G a.val.2) :
    ∃ b : Actual G, (∀ x, ¬Free b.val.1 x) ∧ StrictPath (Width 30) a b ∧
      NeutralPath (Width 30) a b ∧ ∀ s, Buffered (Width 30) s a b := by
  have reg := D.toRotationSystem_isCubic_iff.mp sphere.spherical.cubic
  obtain ⟨tri,sq⟩ := PartialCubicDartSeparation.Realization.girth_of_cyclicallyFive D
    (fun i => (degree_instance_independent i _ _).trans (reg i)) internal.1 (by omega)
  have conn := sphere.primalConnected
  rw [rotationPrimalGraph_toRotationSystem_eq] at conn
  have g : Geometry G :=
    ⟨fun i => (degree_instance_independent i _ _).trans (reg i),
     fun {a b d} => tri a b d,
     fun {a b d e} ab bd de ea ne => Classical.byContradiction (sq a b d e ab bd de ea ne),
     conn,by omega⟩
  obtain ⟨b,w,f⟩ := (sparse g a.property (bare.symm ▸ Density.four_fifths g h)).mpr t
  exact ⟨b,f,w,w.neutral,fun s => ⟨_,w.neutral.paid s⟩⟩

end
end FourColor.Augment.Local.Escort
