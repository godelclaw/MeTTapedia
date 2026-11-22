import MettapediaFourColor.PentagonalSourceAdmissionControl
import MettapediaFourColor.PentagonalAdmissionRepair

/-!
# The actual source-derived cone inherits the closed literal repair

A source-labelled graph homomorphism sends every retained shore edge and
every actual apex edge into the independently coloured literal cap. Its
pullback colours the complete generic source cone. The finite checks are
adjacency and label checks, not stored colouring witnesses. Original
five/six-source ancestry and universal cone colourability are not asserted.
-/
namespace FourColor.PentagonalSourceConeColouring

open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open GoertzelV24FaceOrbitIncidence GoertzelV24FaceDualConnectedness EulerianSphere

noncomputable section
attribute [-instance]
  GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype
set_option backward.isDefEq.respectTransparency false

def sourceLabel : PentagonalSourceAdmissionControl.V → PentagonalAdmissionControl.V :=
  ![0,1,2,3,4,5,6,7,0,0,0,0,0,8,0,9,10,11,12,13,14,0,0,0,0]

theorem edge_check : ∀ d : PentagonalSourceAdmissionControl.graph.Dart,
    (PentagonalSourceAdmissionControl.rawTag d = true ∨
      PentagonalSourceAdmissionControl.rawTag d.symm = true) →
    PentagonalAdmissionControl.graph.Adj (sourceLabel d.fst) (sourceLabel d.snd) := by
  decide +kernel

theorem port_check : ∀ i : Fin 5, PentagonalAdmissionControl.graph.Adj
    15 (sourceLabel (PentagonalSourceAdmissionControl.cycle i)) := by
  decide +kernel

attribute [local instance] Classical.propDecidable
attribute [local instance] GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype

local instance (priority := 2000) sourceAdj :
    DecidableRel PentagonalSourceAdmissionControl.graph.Adj :=
  fun a b => Classical.propDecidable (PentagonalSourceAdmissionControl.graph.Adj a b)

local notation "source" => PentagonalSourceAdmissionControl.source
local notation "sphere" => PentagonalSourceAdmissionControl.sourceSphere
local notation "C" => PentagonalSourceAdmissionControl.cycle
local notation "side" => PentagonalSourceAdmissionControl.side
local notation "cut" => PentagonalSourceAdmissionControl.cut
local notation "S" => FiveCycleNativeDisk.raw (source) (C) (side) (cut)
local notation "H" => FiveCycleNativeCone.graph (source) (C) (side) (cut)

local instance : Fintype (NativeDiskCone.Vertex (S)) :=
  FinsetCoe.fintype (NativeDiskCone.vertices (S))

def label (v : NativeDiskCone.Vertex (S)) : PentagonalAdmissionControl.V :=
  match v.val with
  | Sum.inl w => sourceLabel w.val
  | Sum.inr _ => 15

theorem preserves {a b : NativeDiskCone.Vertex (S)} (edge : (H).Adj a b) :
    PentagonalAdmissionControl.graph.Adj (label a) (label b) := by
  rcases NativeDiskCone.exhaustive (S) a with ⟨u,rfl⟩ | rfl
  · rcases NativeDiskCone.exhaustive (S) b with ⟨v,rfl⟩ | rfl
    · obtain ⟨d,first,last⟩ := (NativeDiskCone.old_adj (S) u v).mp edge
      have kept := d.property
      change NativeFaceSideRotation.keep PentagonalSourceAdmissionControl.system (side) d.val
        at kept
      simp only [NativeFaceSideRotation.keep,PentagonalSourceAdmissionControl.side_at] at kept
      have checked := edge_check d.val kept
      have originalSource := congrArg Subtype.val first
      have target := congrArg Subtype.val last
      change d.val.fst = u.val at originalSource
      change d.val.snd = v.val at target
      simpa only [label,NativeDiskCone.old,originalSource,target] using checked
    · have boundary := (NativeDiskCone.apex_adj (S) u).mp edge.symm
      obtain ⟨i,rfl⟩ := (FiveCycleNativePorts.boundary_iff
        (source) (sphere) (C) (side) (cut) u).mp boundary
      exact (port_check i).symm
  · rcases NativeDiskCone.exhaustive (S) b with ⟨v,rfl⟩ | rfl
    · have boundary := (NativeDiskCone.apex_adj (S) v).mp edge
      obtain ⟨i,rfl⟩ := (FiveCycleNativePorts.boundary_iff
        (source) (sphere) (C) (side) (cut) v).mp boundary
      exact port_check i
    · exact (edge.ne rfl).elim

theorem colourable : (H).Colorable 4 := by
  obtain ⟨colour⟩ := PentagonalAdmissionRepair.colourable
  rw [EulerianSimpleColouring.primal] at colour
  exact ⟨{ toFun := fun v => colour (label v)
           map_rel' := fun edge => colour.valid (preserves edge) }⟩

end
end FourColor.PentagonalSourceConeColouring
