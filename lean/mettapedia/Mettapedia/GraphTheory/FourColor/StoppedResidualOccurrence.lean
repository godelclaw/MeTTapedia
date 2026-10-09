import Mettapedia.GraphTheory.FourColor.StoppedResidualCorridor

/-! # Occurrence supplied by the original residual cap shores

The original 96-vertex shores retain their complete internal incidences.
Their ordered exposed darts are exactly the eighteen input and eighteen
output ports. The generic cap-sewing theorem therefore supplies every
family occurrence without a colouring or assumed later reduction.
-/

namespace Mettapedia.GraphTheory.FourColor.StoppedResidualCorridor

open CubicRotationByteCertificate StoppedRowCommandConsumers.Residual228
open GoertzelV24OpenTangleComposition SerialTangleSmallCutTransfer
open GoertzelV24RotationCutDartDecomposition GoertzelV24DeletedRegionRotationSplice
open ZigzagRing TubeSlab

noncomputable section
attribute [local instance] Classical.propDecidable Classical.decEq
  tubeVertexFintype tubeInteriorFintype
set_option backward.isDefEq.respectTransparency false

theorem retained_iff (v : Fin 228) :
    deletedRegionKeep StoppedResidualRingOccurrence.deleted v ↔ keep v := by
  simp [deletedRegionKeep, StoppedResidualRingOccurrence.deleted]

theorem cap_edges (d : RS.D)
    (hd : deletedRegionKeep StoppedResidualRingOccurrence.deleted (RS.vertOf d))
    (ha : deletedRegionKeep StoppedResidualRingOccurrence.deleted (RS.vertOf (RS.alpha d))) :
    StoppedCapDuals.inside 0 (RS.vertOf d) ↔
      StoppedCapDuals.inside 0 (RS.vertOf (RS.alpha d)) := by
  constructor
  · intro h
    exact StoppedCapDuals.intact_side_checked 0 d h ((retained_iff _).mp ha)
  · intro h
    have back := StoppedCapDuals.intact_side_checked 0 (RS.alpha d) h
      (by rw [RS.alpha_involutive]; exact (retained_iff _).mp hd)
    simpa only [RS.alpha_involutive] using back

theorem cap_ports_checked : ∀ i : Fin 18,
    StoppedCapDuals.inside 0 (RS.vertOf (position 228 (ports.read (2*i.val)))) ∧
      ¬ StoppedCapDuals.inside 0 (RS.vertOf (position 228 (ports.read (2*i.val+1)))) := by
  exact StoppedCapDuals.allChecked_sound _ (by decide +kernel)

theorem cap_boundary_vertex (b : Fin 18 ⊕ Fin 18) :
    (caps.boundaryVert b).val =
      RS.vertOf (position 228 (ports.read (StoppedResidualRingOccurrence.portIndex b))) := by
  change RS.vertOf ((StoppedResidualRingOccurrence.matching b).1.1) = _
  rw [StoppedResidualRingOccurrence.matching_literal]

def shore : LiteralCapSlab.Shore caps where
  inside := fun v => StoppedCapDuals.inside 0 v.val
  edge := fun i => cap_edges i.1.1 i.1.2 i.2
  left := by
    intro i
    rw [cap_boundary_vertex]
    exact (cap_ports_checked i).1
  right := by
    intro i
    rw [cap_boundary_vertex]
    exact (cap_ports_checked i).2

abbrev leftCapSide {W : Type} : CapVertex ⊕ W → Prop := LiteralCapSlab.inner caps shore

/-- Complete incidence and boundary guards are derived for every height and phase. -/
def occurrence (phase : Fin 18) (n : Nat) :
    SlabOf (map phase n) (phasedTube 18 phase n) leftCapSide :=
  LiteralCapSlab.occurrence caps shore (phasedTube 18 phase n)

theorem occurrence_rotation (phase : Fin 18) (n : Nat) :
    (occurrence phase n).RotationCompatible :=
  LiteralCapSlab.occurrence_rotation caps shore (phasedTube 18 phase n)

end
end Mettapedia.GraphTheory.FourColor.StoppedResidualCorridor
