import Mettapedia.GraphTheory.FourColor.StoppedJointSeam
import Mettapedia.GraphTheory.FourColor.RetainedCapField

/-! # A joint native repair for the retained residual caps

Six saturated-region switches and one right-cap palette swap act on a
single original edge field. Every stage keeps the actual retained stars
proper. The final ordered words agree at the shifted seam and descend to
the literal smaller map. The finite base reuses an existing source witness;
no new colouring word is stored. Supply for other cap interiors is separate.
-/

namespace Mettapedia.GraphTheory.FourColor.StoppedResidualJointRepair

open CubicRotationByteCertificate StoppedRowCommandCheck RotationPatchCommands
open RotationPatchKempe GoertzelV24HexagonPairingTargetAwareBoundary
open GoertzelV24DeletedRegionRotationSplice GoertzelV24TwoEdgeCutMinimality
open SerialTangleSmallCutTransfer ZigzagRing Fin.NatCast
open StoppedRowCommandConsumers.Residual228

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

/-- A mask names original edges, so both retained incidences share one update. -/
def command (before : Fin 342 → Color) (pair : TaitColorPair)
    (edges : List Nat) (e : Fin 342) : Color :=
  if edges.contains e.val then Color.swap pair.colors.1 pair.colors.2 (before e)
  else before e

abbrev f0 : Fin 342 → Color := field reconstructedWord

def edges1 : List Nat := [44, 45, 47, 53, 55, 60, 61, 62, 65, 66, 67, 79, 86, 87, 88, 106, 224, 229, 230, 231, 233, 234, 236, 238, 264]

def vertices1 : List Nat := [25, 26, 30, 31, 34, 35, 36, 37, 38, 39, 46, 50, 51, 138, 139, 142, 143, 144, 145, 146, 147, 148, 168, 169]

def flags1 (v : Fin 228) : Bool := vertices1.contains v.val

def f1 : Fin 342 → Color := command f0 .redBlue edges1

theorem stage1 : Admitted RS keep f0 f1 .redBlue flags1 := by
  exact StoppedCapDuals.allChecked_sound _ (by decide +kernel)

run_cmd Lean.logInfo "Retained-cap stage 1 checked."

def edges2 : List Nat := [3, 9, 11, 176, 182, 192, 193, 194, 199, 249]

def vertices2 : List Nat := [4, 5, 108, 116, 117, 118, 120, 155, 157]

def flags2 (v : Fin 228) : Bool := vertices2.contains v.val

def f2 : Fin 342 → Color := command f1 .redPurple edges2

theorem stage2 : Admitted RS keep f1 f2 .redPurple flags2 := by
  exact StoppedCapDuals.allChecked_sound _ (by decide +kernel)

run_cmd Lean.logInfo "Retained-cap stage 2 checked."

def edges3 : List Nat := [5, 8, 41, 43, 44, 46, 48, 50, 177, 178, 183, 196, 197, 200, 201, 202, 204, 205, 250, 252, 253, 254, 256, 257, 258, 259]

def vertices3 : List Nat := [3, 23, 24, 25, 26, 27, 28, 105, 109, 119, 121, 122, 123, 124, 125, 126, 156, 158, 159, 160, 161, 162, 163, 164, 165]

def flags3 (v : Fin 228) : Bool := vertices3.contains v.val

def f3 : Fin 342 → Color := command f2 .redPurple edges3

theorem stage3 : Admitted RS keep f2 f3 .redPurple flags3 := by
  exact StoppedCapDuals.allChecked_sound _ (by decide +kernel)

run_cmd Lean.logInfo "Retained-cap stage 3 checked."

def edges4 : List Nat := [127, 128, 132, 134]

def vertices4 : List Nat := [75, 79, 80]

def flags4 (v : Fin 228) : Bool := vertices4.contains v.val

def f4 : Fin 342 → Color := command f3 .redBlue edges4

theorem stage4 : Admitted RS keep f3 f4 .redBlue flags4 := by
  exact StoppedCapDuals.allChecked_sound _ (by decide +kernel)

run_cmd Lean.logInfo "Retained-cap stage 4 checked."

def edges5 : List Nat := [132, 136, 166, 173, 299, 301]

def vertices5 : List Nat := [80, 102, 194, 195, 196]

def flags5 (v : Fin 228) : Bool := vertices5.contains v.val

def f5 : Fin 342 → Color := command f4 .redPurple edges5

theorem stage5 : Admitted RS keep f4 f5 .redPurple flags5 := by
  exact StoppedCapDuals.allChecked_sound _ (by decide +kernel)

run_cmd Lean.logInfo "Retained-cap stage 5 checked."

def edges6 : List Nat := [154, 166, 172, 174, 301, 302, 305, 308]

def vertices6 : List Nat := [102, 103, 195, 196, 198, 200, 202]

def flags6 (v : Fin 228) : Bool := vertices6.contains v.val

def f6 : Fin 342 → Color := command f5 .redBlue edges6

theorem stage6 : Admitted RS keep f5 f6 .redBlue flags6 := by
  exact StoppedCapDuals.allChecked_sound _ (by decide +kernel)

run_cmd Lean.logInfo "Retained-cap stage 6 checked."

def edges7 : List Nat := [2, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 25, 26, 29, 31, 33, 36, 38, 39, 40, 58, 70, 72, 74, 75, 76, 77, 78, 83, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 101, 102, 103, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 127, 128, 132, 134, 135, 136, 154, 166, 168, 170, 171, 172, 173, 174, 180, 184, 185, 186, 187, 188, 189, 190, 191, 267, 268, 269, 270, 271, 272, 273, 274, 275, 276, 277, 278, 279, 280, 281, 282, 283, 284, 285, 286, 287, 288, 289, 290, 291, 292, 293, 294, 295, 296, 297, 298, 299, 300, 301, 302, 303, 304, 305, 306, 307, 308, 309, 310, 311, 312, 313, 314, 315, 316, 317, 318, 319, 320, 321, 322, 323, 324, 325, 326, 327, 328, 329, 330, 331, 332, 333, 334, 335, 336, 337, 338, 339, 340, 341]

def vertices7 : List Nat := [6, 7, 8, 9, 10, 11, 13, 15, 18, 21, 22, 43, 44, 45, 52, 53, 54, 55, 56, 57, 59, 60, 63, 64, 65, 66, 67, 68, 75, 79, 80, 101, 102, 103, 110, 111, 112, 113, 114, 115, 172, 173, 174, 175, 176, 177, 178, 179, 180, 181, 182, 183, 184, 185, 186, 187, 188, 189, 190, 191, 192, 193, 194, 195, 196, 197, 198, 199, 200, 201, 202, 203, 204, 205, 206, 207, 208, 209, 210, 211, 212, 213, 214, 215, 216, 217, 218, 219, 220, 221, 222, 223, 224, 225, 226, 227]

def flags7 (v : Fin 228) : Bool := vertices7.contains v.val

def f7 : Fin 342 → Color := command f6 .redBlue edges7

theorem stage7 : Admitted RS keep f6 f7 .redBlue flags7 := by
  exact StoppedCapDuals.allChecked_sound _ (by decide +kernel)

run_cmd Lean.logInfo "Retained-cap stage 7 checked."

theorem initial_proper : LocalProper RS keep f0 := by
  have h := starProper_local source source_valid (fun _ => True)
    (field reconstructedWord) reconstructed_proper
  exact ⟨fun d _ => h.1 d trivial, fun d e _ => h.2 d e trivial⟩

theorem proper1 : LocalProper RS keep f1 :=
  admitted_proper RS keep f0 f1 .redBlue flags1 stage1 initial_proper

theorem proper2 : LocalProper RS keep f2 :=
  admitted_proper RS keep f1 f2 .redPurple flags2 stage2 proper1

theorem proper3 : LocalProper RS keep f3 :=
  admitted_proper RS keep f2 f3 .redPurple flags3 stage3 proper2

theorem proper4 : LocalProper RS keep f4 :=
  admitted_proper RS keep f3 f4 .redBlue flags4 stage4 proper3

theorem proper5 : LocalProper RS keep f5 :=
  admitted_proper RS keep f4 f5 .redPurple flags5 stage5 proper4

theorem proper6 : LocalProper RS keep f6 :=
  admitted_proper RS keep f5 f6 .redBlue flags6 stage6 proper5

theorem proper7 : LocalProper RS keep f7 :=
  admitted_proper RS keep f6 f7 .redBlue flags7 stage7 proper6

/-- Every stage is a physical saturated-region switch on the same retained tangle. -/
theorem physical_history :
    PhysicalStage source source_valid keep f0 f1 .redBlue ∧
    PhysicalStage source source_valid keep f1 f2 .redPurple ∧
    PhysicalStage source source_valid keep f2 f3 .redPurple ∧
    PhysicalStage source source_valid keep f3 f4 .redBlue ∧
    PhysicalStage source source_valid keep f4 f5 .redPurple ∧
    PhysicalStage source source_valid keep f5 f6 .redBlue ∧
    PhysicalStage source source_valid keep f6 f7 .redBlue := by
  exact ⟨stage_physical source source_valid keep f0 f1 .redBlue flags1 stage1,
    stage_physical source source_valid keep f1 f2 .redPurple flags2 stage2,
    stage_physical source source_valid keep f2 f3 .redPurple flags3 stage3,
    stage_physical source source_valid keep f3 f4 .redBlue flags4 stage4,
    stage_physical source source_valid keep f4 f5 .redPurple flags5 stage5,
    stage_physical source source_valid keep f5 f6 .redBlue flags6 stage6,
    stage_physical source source_valid keep f6 f7 .redBlue flags7 stage7⟩

/-- All eighteen equalities use the same repaired field. -/
theorem native_joint : ∀ i : Fin 18,
    f7 (source.edge (position 228 (ports.read
      (StoppedResidualRingOccurrence.portIndex (.inr i))))) =
    f7 (source.edge (position 228 (ports.read
      (StoppedResidualRingOccurrence.portIndex (.inl (i+1)))))) := by
  exact StoppedCapDuals.allChecked_sound _ (by decide +kernel)

noncomputable section
attribute [local instance] Classical.propDecidable Classical.decEq
  tubeVertexFintype tubeInteriorFintype
set_option maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false

/-- The open cap witness reads original edge identities after the common history. -/
theorem cap_proper :
    OpenTangleClosedWitness.IsColor StoppedResidualCorridor.caps
      (fun d => f7 (RS.edgeOf (OriginalCapShortReturns.reading RS
        (deletedRegionKeep StoppedResidualRingOccurrence.deleted)
        StoppedResidualRingOccurrence.matching d))) := by
  apply OriginalCapShortReturns.open_field
  exact ⟨fun d hd => proper7.1 d ((StoppedResidualCorridor.retained_iff _).mp hd),
    fun d e hd => proper7.2 d e ((StoppedResidualCorridor.retained_iff _).mp hd)⟩

/-- Native closure of the literal 192-vertex map, without the complete theorem. -/
theorem terminal_colorable : RotationSystemTaitColorable StoppedJointSeam.Residual.smaller := by
  let capColour := fun d => f7 (RS.edgeOf (OriginalCapShortReturns.reading RS
    (deletedRegionKeep StoppedResidualRingOccurrence.deleted)
    StoppedResidualRingOccurrence.matching d))
  apply JointStoppingSeamReduction.terminal_colour 18 StoppedResidualCorridor.caps
    StoppedResidualCorridor.shore StoppedJointSeam.residual_ports
    StoppedJointSeam.Residual.source_class capColour
  · exact cap_proper
  · intro i
    have port (b : Fin 18 ⊕ Fin 18) : capColour (.inr b) =
        f7 (RS.edgeOf (position 228 (ports.read
          (StoppedResidualRingOccurrence.portIndex b)))) := by
      change f7 (RS.edgeOf (StoppedResidualRingOccurrence.matching b).1.1) = _
      rw [StoppedResidualRingOccurrence.matching_literal]
    rw [port, port]
    exact native_joint i

/-- The stopped source receives the native base through the universal reduction. -/
theorem source_colorable : RotationSystemTaitColorable StoppedJointSeam.Residual.source := by
  obtain ⟨c,hc⟩ := terminal_colorable
  obtain ⟨full,hfull,_⟩ := StoppedJointSeam.Residual.reducing_stop.2.2.2 c hc
  exact ⟨full,hfull⟩

theorem phase_zero_one_colorable :
    RotationSystemTaitColorable (StoppedResidualCorridor.map 0 1) := by
  change RotationSystemTaitColorable (StoppedResidualCorridor.caps.composeRotationSystem
    (asOpen (phasedTube 18 0 1)) (Equiv.refl _))
  rw [phasedTube_zero]
  exact source_colorable

/-- Arbitrarily many literal shortenings end at this same native stopping map. -/
theorem aligned_odd_height_colorable (phase : Fin 18) (r : Nat)
    (aligned : phase + (r : Fin 18) = 0) :
    RotationSystemTaitColorable (StoppedResidualCorridor.map phase (1+2*r)) := by
  have base : RotationSystemTaitColorable
      (StoppedResidualCorridor.map (phase+(r : Fin 18)) 1) := by
    rw [aligned]
    exact phase_zero_one_colorable
  obtain ⟨c,hc⟩ := base
  obtain ⟨full,hfull,_⟩ := phaseClosed_reconstruct_many 18 StoppedResidualCorridor.caps
    (Equiv.refl _) phase 1 r c hc
  exact ⟨full,hfull⟩

/-- The original cap geometry supplies an occurrence independently at every height. -/
theorem recognized_odd_branch (phase : Fin 18) (r : Nat)
    (aligned : phase + (r : Fin 18) = 0) :
    BridgelessSphericalCubicMapData (StoppedResidualCorridor.map phase (1+2*r)) ∧
      Nonempty (TubeSlab.SlabOf (StoppedResidualCorridor.map phase (1+2*r))
        (phasedTube 18 phase (1+2*r)) StoppedResidualCorridor.leftCapSide) ∧
      (StoppedResidualCorridor.occurrence phase (1+2*r)).RotationCompatible ∧
      RotationSystemTaitColorable (StoppedResidualCorridor.map phase (1+2*r)) :=
  ⟨StoppedResidualCorridor.map_class phase (1+2*r),
    ⟨StoppedResidualCorridor.occurrence phase (1+2*r)⟩,
    StoppedResidualCorridor.occurrence_rotation phase (1+2*r),
    aligned_odd_height_colorable phase r aligned⟩

theorem odd_branch_vertices (r : Nat) :
    Fintype.card (StoppedResidualCorridor.CapVertex ⊕ (tube 18 (1+2*r)).V) = 264+72*r := by
  rw [StoppedResidualCorridor.vertex_count]
  ring

end
end Mettapedia.GraphTheory.FourColor.StoppedResidualJointRepair
