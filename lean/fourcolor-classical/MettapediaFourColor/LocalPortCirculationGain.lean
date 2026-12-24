import MettapediaFourColor.LocalPortOffers
import MettapediaFourColor.LocalPortTripleGain

/-!
# From a selected source to strict gain

The circulation chooses an edge in the dual before invoking Single.
Only the flow at this one edge is used. Even when many contacts
participate, the final assignment comes from one exterior class.
-/
namespace FourColor.Augment.Local.Port.Dual.Moment.Triple
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open GoertzelV24FaceOrbitIncidence GoertzelV24TwoEdgeCutMinimality
open GoertzelV24OrbitFaceCyclicOrder GoertzelV24BridgelessFaceTwoSided
open GoertzelV24TwoDefectParity
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
attribute [local instance] Classical.propDecidable
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {D : Data G} (sphere : BridgelessSphericalCubicMapData D.toRotationSystem)
  {H : SimpleGraph (Face D)} (a : ReadsGraph D H) (g : Geometry G)
  (singles : ∀ i j, G.Adj i j → ∃ f, Single G i j f)
  {S B : Face D → Prop} {e : H.Dart}

include sphere a g singles

variable [H.LocallyFinite] {R : Data H} (atlas : Atlas R)
  {s : V → F2} {U : Finset V} (state : Narrow G s U)

include atlas state

theorem circulation_gain {A : Finset H.Dart} (net : Circulates R S A)
    (live : A.Nonempty) : ∃ v, Better G s v := by
  obtain ⟨w,_,_,win⟩ := net.choose live atlas
  obtain ⟨p,start⟩ := entry_at sphere a g singles w
  obtain ⟨_,_,ok⟩ := win p start
  exact gain_of_tait g state (a.colour sphere g ok)

theorem offer_gain (source : B e.snd) (sends : ∀ x, B x → Offers R S B x) :
    ∃ v, Better G s v := by
  rcases choose_source (e := e) (S := S) atlas source with ⟨w,_,win⟩|⟨b,hb,no⟩
  · obtain ⟨p,start⟩ := entry_at sphere a g singles w
    obtain ⟨_,_,ok⟩ := win p start
    exact gain_of_tait g state (a.colour sphere g ok)
  exact (no (sends _ hb)).elim

end
end FourColor.Augment.Local.Port.Dual.Moment.Triple
