import MettapediaFourColor.LocalPortTripleSelect
import MettapediaFourColor.LocalPortMomentGain

/-!
# From geometric return to strict improvement

The dual graph is specified by its incidence relation. A supplied
single zero at the source gives a complete initial assignment.
An exterior route ending in a proper assignment yields a Tait
colouring, hence strict improvement of the original signed state.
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

theorem entry_at (e : H.Dart) : ∃ p, Defect H e.fst e.snd p := by
  obtain ⟨d,l,r⟩ := (a _ _).mp e.adj
  obtain ⟨f,single⟩ := singles d.fst d.snd d.adj
  obtain ⟨p,b⟩ := integrate D sphere g (entry single)
  have w := a.defect (m := d) sphere g single b
  rw [l,r] at w
  exact ⟨p,w⟩

variable [H.LocallyFinite] {R : Data H} (atlas : Atlas R)
  {s : V → F2} {U : Finset V} (state : Narrow G s U)

include atlas state

theorem gain {A : Finset H.Dart} (net : Returns R S A)
    (source : e ∈ A) : ∃ v, Better G s v := by
  obtain ⟨_,start⟩ := entry_at sphere a g singles e
  obtain ⟨_,_,ok⟩ := net.colour atlas source start
  exact gain_of_tait g state (a.colour sphere g ok)

theorem select_gain (source : B e.snd) (sends : ∀ x, B x → Sends R S B x) :
    ∃ v, Better G s v := by
  obtain ⟨_,start⟩ := entry_at sphere a g singles e
  obtain ⟨_,_,ok⟩ := all_send (e := e) atlas source sends start
  exact gain_of_tait g state (a.colour sphere g ok)

end
end FourColor.Augment.Local.Port.Dual.Moment.Triple
