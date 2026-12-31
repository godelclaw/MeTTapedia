import MettapediaFourColor.LocalSupportFaces
import MettapediaFourColor.LocalSupportPrice
import MettapediaFourColor.LocalBalance
import MettapediaFourColor.LocalReference

/-!
# Every failed opening has a saturated circuit for every joint return
-/
namespace FourColor.Augment.Local.Port.Dual.Moment.Phase.Support
open SimpleGraph Finset Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open GoertzelV24FaceOrbitIncidence GoertzelV24FaceDualConnectedness
open GoertzelV24InducedHexCorridorTypes GoertzelV24TwoEdgeCutMinimality
open GoertzelV24BridgelessFaceTwoSided
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10

attribute [local instance] Classical.propDecidable
open Region.Cut
variable {V : Type} {G F H M : SimpleGraph V} {S : V → Prop} {i j : V}

/-- Both binary systems are real even subgraphs of G. The contact d
is oriented only to specify the incident faces for the first trial. -/
structure Pressure (G : SimpleGraph V) (x y : V) : Prop where
  supplied : ∃ F H, Partner G F H x y
  single : ∀ F H, Partner G F H x y → ∀ u, Crossing G F H u → ∃ i, Mixed F H u i
  double : ∀ F H, Partner G F H x y → ∀ u v, Joint G F H u v →
    ∃ i, Saturated F H (paint F H u v) i

variable [Fintype V] [DecidableRel G.Adj] {x y : V}

theorem obstruction (g : Geometry G) (s : ∃ f, Single G x y f) (fail : ¬TaitColorable G) :
    Pressure G x y := by
  obtain ⟨f,w⟩ := s
  obtain ⟨b,c,e⟩ := w.equalize g fail
  refine ⟨e.partners g,?_,?_⟩
  · intro F H p u b
    by_contra no
    obtain ⟨_,_,a,_,t,h⟩ := (exact_crossing g p.first p.second).mpr ⟨u,b,no⟩
    exact fail (duet_finish g a t h)
  intro F H p u v r
  exact (r.trial g p.first p.second).obstruction g p.first p.second fail

theorem Pressure.impossible (g : Geometry G) (p : Pressure G x y) : ¬TaitColorable G := by
  intro t
  obtain ⟨F,H,b⟩ := p.supplied
  obtain ⟨u,v,c,r⟩ := (pair_criterion g b).mp t
  exact r (p.double _ _ b _ _ c)

variable [DecidableEq V] (D : Data G) (sph : BridgelessSphericalCubicMapData D.toRotationSystem)

include sph in
theorem facial_pressure (g : Geometry G) (five : CyclicallyFiveEdgeConnected G)
    (d : G.Dart) (p : Pressure G d.fst d.snd) (a : Partner G F H d.fst d.snd) :
    (∃ i, Mixed F H (rimBit D (left D d)) i) ∧
    ∃ i, Saturated F H (paint F H (rimBit D (left D d)) (rimBit D (left D d.symm))) i := by
  have b := rim_joint D sph g five d a
  exact ⟨p.single _ _ a _ b.a,p.double _ _ a _ _ b⟩

omit [DecidableEq V] in
/-- An improvement from any one opening, on the full native graph. -/
theorem gain (g : Geometry G) {r : V → F2} {U : Finset V}
    (st : Narrow G r U) (m : Local.Full G F) (n : Local.Full G H)
    {d u : Sym2 V → Ink} (b : Joint G F H d u)
    (s : ¬∃ i, Saturated F H (paint F H d u) i) : ∃ q, Better G r q :=
  gain_of_tait g st (b.finish g m n s)

end
end FourColor.Augment.Local.Port.Dual.Moment.Phase.Support
