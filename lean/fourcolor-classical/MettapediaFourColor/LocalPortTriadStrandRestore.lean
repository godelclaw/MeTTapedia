import MettapediaFourColor.LocalPortTriadStrandAnchor
import MettapediaFourColor.LocalPortTriadGlobal

/-!
# Reconstructing every edge of the least successful choice
-/
namespace FourColor.Augment.Local.Port.Vertex.Tally.Triad
open SimpleGraph Relation Mettapedia.GraphTheory.FourColor
open SimpleGraphDartRotation ExceptionalCoreOrientation ExceptionalOverlap
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
attribute [local instance] Classical.propDecidable

open Port.Dual Binary.Restore Gram
namespace Strand
open Port.Dual Dual.Moment Binary.Restore
open GoertzelV24FaceOrbitIncidence GoertzelV24TwoEdgeCutMinimality
open GoertzelV24BridgelessFaceTwoSided
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {D : Data G} (sphere : BridgelessSphericalCubicMapData D.toRotationSystem) (g : Geometry G)
  {H : SimpleGraph (Face D)} (read : ReadsGraph D H)
  {a b c : Face D → Face D → Trit} {r : Spot H} {d : Bool}
include sphere g read

theorem exact_reconstruction (ha : Conserves H a) (hb : Conserves H b)
    (hc : Conserves H c) (sa : ∀ i j, a i j = a j i)
    (sb : ∀ i j, b i j = b j i) (sc : ∀ i j, c i j = c j i)
    (h : Rooted a b c r) :
    (∃ U V : Spot H → Prop, Whole a U ∧ Whole c V ∧ Realised H (merge a b c U V)) ↔
      ∃ d, ¬ Conflict a b c r d := by
  rw [← criterion h]
  constructor
  · rintro ⟨U,V,l,k,w⟩
    exact ⟨U,V,l,k,(realises sphere g read (merge_sum l k ha hb hc)
      (merge_symm sa sb sc U V)).mp w⟩
  · rintro ⟨U,V,l,k,w⟩
    exact ⟨U,V,l,k,(realises sphere g read (merge_sum l k ha hb hc)
      (merge_symm sa sb sc U V)).mpr w⟩

theorem restore (ha : Conserves H a) (hb : Conserves H b)
    (hc : Conserves H c) (sa : ∀ i j, a i j = a j i)
    (sb : ∀ i j, b i j = b j i) (sc : ∀ i j, c i j = c j i)
    (h : Rooted a b c r) (clear : ¬ Conflict a b c r d) :
    Realised H (merge a b c (reaches a b c r d false) (reaches a b c r d true)) := by
  obtain ⟨l,k,w⟩ := exact_rules.mp (h.grow clear)
  exact (realises sphere g read (merge_sum l k ha hb hc)
    (merge_symm sa sb sc _ _)).mpr w

end Strand

end
end FourColor.Augment.Local.Port.Vertex.Tally.Triad
