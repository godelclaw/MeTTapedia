import Mettapedia.GraphTheory.FourColor.StoppedRowCommandCheck

/-! A literal smaller-map input and a compact supplied joint repair.
Every original retained incidence is checked. This finite consumer
does not assert a universal repair or a uniform stage bound. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 12000000

namespace Mettapedia.GraphTheory.FourColor.StoppedRowCommandConsumers.ChordedC32

open CubicRotationByteCertificate StoppedRowCommandCheck
open RotationPatchCommands RotationPatchKempe
open GoertzelV24HexagonPairingTargetAwareBoundary

def sourceNeighboursPage0 : ByteArray := ByteArray.mk #[
  1, 0, 2, 0, 3, 0, 0, 0, 4, 0, 5, 0, 0, 0, 6, 0, 7, 0, 0, 0, 8, 0, 9, 0, 1, 0, 9, 0, 10, 0, 1, 0,
  11, 0, 12, 0, 2, 0, 12, 0, 13, 0, 2, 0, 14, 0, 15, 0, 3, 0, 15, 0, 16, 0, 3, 0, 17, 0, 4, 0, 4, 0, 18, 0,
  11, 0, 5, 0, 10, 0, 19, 0, 5, 0, 20, 0, 6, 0, 6, 0, 21, 0, 14, 0, 7, 0, 13, 0, 22, 0, 7, 0, 23, 0, 8, 0,
  8, 0, 24, 0, 17, 0, 9, 0, 16, 0, 25, 0, 10, 0, 25, 0, 26, 0, 11, 0, 27, 0, 20, 0, 12, 0, 19, 0, 21, 0, 13, 0
]

def sourceNeighboursPage1 : ByteArray := ByteArray.mk #[
  20, 0, 28, 0, 14, 0, 29, 0, 23, 0, 15, 0, 22, 0, 24, 0, 16, 0, 23, 0, 30, 0, 17, 0, 30, 0, 18, 0, 18, 0, 31, 0,
  27, 0, 19, 0, 26, 0, 28, 0, 21, 0, 27, 0, 29, 0, 22, 0, 28, 0, 31, 0, 24, 0, 31, 0, 25, 0, 26, 0, 30, 0, 29, 0
]

def sourceNeighbours : Table where
  size := 96
  pages p := match p with
    | 0 => sourceNeighboursPage0
    | 1 => sourceNeighboursPage1
    | _ => ByteArray.empty

def sourceIncidencePage0 : ByteArray := ByteArray.mk #[
  0, 0, 1, 0, 2, 0, 0, 0, 3, 0, 4, 0, 1, 0, 5, 0, 6, 0, 2, 0, 7, 0, 8, 0, 3, 0, 9, 0, 10, 0, 4, 0,
  11, 0, 12, 0, 5, 0, 13, 0, 14, 0, 6, 0, 15, 0, 16, 0, 7, 0, 17, 0, 18, 0, 8, 0, 19, 0, 9, 0, 10, 0, 21, 0,
  20, 0, 11, 0, 20, 0, 22, 0, 12, 0, 23, 0, 13, 0, 14, 0, 25, 0, 24, 0, 15, 0, 24, 0, 26, 0, 16, 0, 27, 0, 17, 0,
  18, 0, 29, 0, 28, 0, 19, 0, 28, 0, 30, 0, 21, 0, 31, 0, 32, 0, 22, 0, 34, 0, 33, 0, 23, 0, 33, 0, 35, 0, 25, 0
]

def sourceIncidencePage1 : ByteArray := ByteArray.mk #[
  35, 0, 36, 0, 26, 0, 38, 0, 37, 0, 27, 0, 37, 0, 39, 0, 29, 0, 39, 0, 40, 0, 30, 0, 41, 0, 31, 0, 32, 0, 43, 0,
  42, 0, 34, 0, 42, 0, 44, 0, 36, 0, 44, 0, 45, 0, 38, 0, 45, 0, 46, 0, 40, 0, 47, 0, 41, 0, 43, 0, 47, 0, 46, 0
]

def sourceIncidence : Table where
  size := 96
  pages p := match p with
    | 0 => sourceIncidencePage0
    | 1 => sourceIncidencePage1
    | _ => ByteArray.empty

def sourceMatesPage0 : ByteArray := ByteArray.mk #[
  3, 0, 6, 0, 9, 0, 0, 0, 12, 0, 15, 0, 1, 0, 18, 0, 21, 0, 2, 0, 24, 0, 27, 0, 4, 0, 29, 0, 30, 0, 5, 0,
  33, 0, 36, 0, 7, 0, 38, 0, 39, 0, 8, 0, 42, 0, 45, 0, 10, 0, 47, 0, 48, 0, 11, 0, 51, 0, 13, 0, 14, 0, 54, 0,
  34, 0, 16, 0, 32, 0, 57, 0, 17, 0, 60, 0, 19, 0, 20, 0, 63, 0, 43, 0, 22, 0, 41, 0, 66, 0, 23, 0, 69, 0, 25, 0,
  26, 0, 72, 0, 52, 0, 28, 0, 50, 0, 75, 0, 31, 0, 77, 0, 78, 0, 35, 0, 81, 0, 61, 0, 37, 0, 59, 0, 64, 0, 40, 0
]

def sourceMatesPage1 : ByteArray := ByteArray.mk #[
  62, 0, 84, 0, 44, 0, 87, 0, 70, 0, 46, 0, 68, 0, 73, 0, 49, 0, 71, 0, 90, 0, 53, 0, 92, 0, 55, 0, 56, 0, 93, 0,
  82, 0, 58, 0, 80, 0, 85, 0, 65, 0, 83, 0, 88, 0, 67, 0, 86, 0, 95, 0, 74, 0, 94, 0, 76, 0, 79, 0, 91, 0, 89, 0
]

def sourceMates : Table where
  size := 96
  pages p := match p with
    | 0 => sourceMatesPage0
    | 1 => sourceMatesPage1
    | _ => ByteArray.empty

def sourceRepresentativesPage0 : ByteArray := ByteArray.mk #[
  0, 0, 1, 0, 2, 0, 4, 0, 5, 0, 7, 0, 8, 0, 10, 0, 11, 0, 13, 0, 14, 0, 16, 0, 17, 0, 19, 0, 20, 0, 22, 0,
  23, 0, 25, 0, 26, 0, 28, 0, 32, 0, 31, 0, 35, 0, 37, 0, 41, 0, 40, 0, 44, 0, 46, 0, 50, 0, 49, 0, 53, 0, 55, 0,
  56, 0, 59, 0, 58, 0, 62, 0, 65, 0, 68, 0, 67, 0, 71, 0, 74, 0, 76, 0, 80, 0, 79, 0, 83, 0, 86, 0, 89, 0, 91, 0
]

def sourceRepresentatives : Table where
  size := 48
  pages p := match p with
    | 0 => sourceRepresentativesPage0
    | _ => ByteArray.empty

def source : Code 32 48 where
  neighbours := sourceNeighbours
  edges := sourceIncidence
  mates := sourceMates
  representatives := sourceRepresentatives

theorem source_valid : source.Valid := by decide +kernel

def smallNeighboursPage0 : ByteArray := ByteArray.mk #[
  5, 0, 3, 0, 4, 0, 8, 0, 5, 0, 6, 0, 14, 0, 6, 0, 7, 0, 0, 0, 8, 0, 9, 0, 0, 0, 10, 0, 17, 0, 1, 0,
  0, 0, 11, 0, 1, 0, 12, 0, 2, 0, 2, 0, 13, 0, 19, 0, 1, 0, 14, 0, 3, 0, 3, 0, 15, 0, 10, 0, 4, 0, 9, 0,
  16, 0, 5, 0, 17, 0, 12, 0, 6, 0, 11, 0, 13, 0, 7, 0, 12, 0, 18, 0, 8, 0, 2, 0, 15, 0, 9, 0, 14, 0, 19, 0,
  10, 0, 19, 0, 18, 0, 11, 0, 4, 0, 18, 0, 13, 0, 17, 0, 16, 0, 15, 0, 7, 0, 16, 0
]

def smallNeighbours : Table where
  size := 60
  pages p := match p with
    | 0 => smallNeighboursPage0
    | _ => ByteArray.empty

def smallIncidencePage0 : ByteArray := ByteArray.mk #[
  2, 0, 0, 0, 1, 0, 5, 0, 3, 0, 4, 0, 8, 0, 6, 0, 7, 0, 0, 0, 9, 0, 10, 0, 1, 0, 11, 0, 12, 0, 3, 0,
  2, 0, 13, 0, 4, 0, 14, 0, 6, 0, 7, 0, 15, 0, 16, 0, 5, 0, 17, 0, 9, 0, 10, 0, 19, 0, 18, 0, 11, 0, 18, 0,
  20, 0, 13, 0, 22, 0, 21, 0, 14, 0, 21, 0, 23, 0, 15, 0, 23, 0, 24, 0, 17, 0, 8, 0, 25, 0, 19, 0, 25, 0, 26, 0,
  20, 0, 28, 0, 27, 0, 22, 0, 12, 0, 29, 0, 24, 0, 29, 0, 27, 0, 26, 0, 16, 0, 28, 0
]

def smallIncidence : Table where
  size := 60
  pages p := match p with
    | 0 => smallIncidencePage0
    | _ => ByteArray.empty

def smallMatesPage0 : ByteArray := ByteArray.mk #[
  16, 0, 9, 0, 12, 0, 24, 0, 15, 0, 18, 0, 43, 0, 20, 0, 21, 0, 1, 0, 26, 0, 27, 0, 2, 0, 30, 0, 52, 0, 4, 0,
  0, 0, 33, 0, 5, 0, 36, 0, 7, 0, 8, 0, 39, 0, 58, 0, 3, 0, 42, 0, 10, 0, 11, 0, 45, 0, 31, 0, 13, 0, 29, 0,
  48, 0, 17, 0, 51, 0, 37, 0, 19, 0, 35, 0, 40, 0, 22, 0, 38, 0, 54, 0, 25, 0, 6, 0, 46, 0, 28, 0, 44, 0, 57, 0,
  32, 0, 59, 0, 56, 0, 34, 0, 14, 0, 55, 0, 41, 0, 53, 0, 50, 0, 47, 0, 23, 0, 49, 0
]

def smallMates : Table where
  size := 60
  pages p := match p with
    | 0 => smallMatesPage0
    | _ => ByteArray.empty

def smallRepresentativesPage0 : ByteArray := ByteArray.mk #[
  1, 0, 2, 0, 0, 0, 4, 0, 5, 0, 3, 0, 7, 0, 8, 0, 6, 0, 10, 0, 11, 0, 13, 0, 14, 0, 17, 0, 19, 0, 22, 0,
  23, 0, 25, 0, 29, 0, 28, 0, 32, 0, 35, 0, 34, 0, 38, 0, 41, 0, 44, 0, 47, 0, 50, 0, 49, 0, 53, 0
]

def smallRepresentatives : Table where
  size := 30
  pages p := match p with
    | 0 => smallRepresentativesPage0
    | _ => ByteArray.empty

def small : Code 20 30 where
  neighbours := smallNeighbours
  edges := smallIncidence
  mates := smallMates
  representatives := smallRepresentatives

theorem small_valid : small.Valid := by decide +kernel

def keepWord : ByteArray := ByteArray.mk #[
  0, 0, 0, 1, 0, 1, 1, 0, 1, 1, 0, 1, 1, 1, 0, 1, 1, 1, 0, 1, 1, 1, 0, 1, 1, 1, 0, 1, 1, 0, 1, 0
]

def chartPage0 : ByteArray := ByteArray.mk #[
  0, 0, 1, 0, 11, 0, 0, 0, 2, 0, 1, 0, 2, 0, 10, 0, 3, 0, 4, 0, 3, 0, 5, 0, 6, 0, 7, 0, 9, 0, 8, 0,
  9, 0, 10, 0, 4, 0, 11, 0, 12, 0, 13, 0, 8, 0, 14, 0, 15, 0, 16, 0, 5, 0, 17, 0, 18, 0, 7, 0, 19, 0, 6, 0
]

def chart : Table where
  size := 32
  pages p := match p with
    | 0 => chartPage0
    | _ => ByteArray.empty

def embeddingPage0 : ByteArray := ByteArray.mk #[
  3, 0, 5, 0, 6, 0, 8, 0, 9, 0, 11, 0, 12, 0, 13, 0, 15, 0, 16, 0, 17, 0, 19, 0, 20, 0, 21, 0, 23, 0, 24, 0,
  25, 0, 27, 0, 28, 0, 30, 0
]

def embedding : Table where
  size := 20
  pages p := match p with
    | 0 => embeddingPage0
    | _ => ByteArray.empty

def rowPage0 : ByteArray := ByteArray.mk #[
  0, 0, 1, 0, 4, 0, 10, 0, 18, 0, 26, 0, 31, 0, 29, 0, 22, 0, 14, 0, 7, 0, 2, 0
]

def row : Table where
  size := 12
  pages p := match p with
    | 0 => rowPage0
    | _ => ByteArray.empty

def portsPage0 : ByteArray := ByteArray.mk #[
  9, 0, 15, 0, 29, 0, 34, 0, 77, 0, 82, 0, 91, 0, 86, 0, 70, 0, 41, 0, 45, 0, 18, 0
]

def ports : Table where
  size := 12
  pages p := match p with
    | 0 => portsPage0
    | _ => ByteArray.empty

def edgeMapPage0 : ByteArray := ByteArray.mk #[
  0, 0, 0, 0, 2, 0, 0, 0, 5, 0, 8, 0, 0, 0, 0, 0, 1, 0, 12, 0, 0, 0, 3, 0, 4, 0, 6, 0, 7, 0, 0, 0,
  5, 0, 9, 0, 10, 0, 11, 0, 2, 0, 0, 0, 13, 0, 14, 0, 16, 0, 15, 0, 0, 0, 17, 0, 18, 0, 19, 0, 20, 0, 27, 0,
  0, 0, 21, 0, 22, 0, 23, 0, 24, 0, 8, 0, 0, 0, 25, 0, 26, 0, 28, 0, 12, 0, 0, 0, 29, 0, 27, 0, 0, 0, 16, 0
]

def edgeMap : Table where
  size := 48
  pages p := match p with
    | 0 => edgeMapPage0
    | _ => ByteArray.empty

def smallWord : ByteArray := ByteArray.mk #[
  2, 3, 1, 2, 1, 3, 2, 1, 3, 1, 3, 2, 1, 3, 3, 3, 2, 2, 1, 2, 3, 1, 2, 2, 1, 1, 3, 2, 1, 3
]

def keep : Fin 32 → Prop := retained keepWord
abbrev RS := source.rotation source_valid
instance : DecidablePred keep := fun v => inferInstanceAs (Decidable (retained keepWord v))

theorem literal_deletion : LiteralDeletion source small keep 6 chart embedding row ports := by
  decide +kernel

theorem smaller_proper : StarProper small (fun _ => True) (field smallWord) := by
  decide +kernel

theorem incidence : IncidencePullback source small keep chart edgeMap := by decide +kernel

def smallerColouring : (small.rotation small_valid).EdgeColoring Color :=
  colouringOfLocal (small.rotation small_valid) (field smallWord)
    (starProper_local small small_valid _ _ smaller_proper)

theorem smaller_tait : (small.rotation small_valid).IsTaitEdgeColoring smallerColouring :=
  colouringOfLocal_tait (small.rotation small_valid) _
    (starProper_local small small_valid _ _ smaller_proper)

def start : Fin 48 → Color := pullback edgeMap
  (field smallWord : Fin 30 → Color)

theorem start_proper : LocalProper RS keep start :=
  pullback_proper source source_valid small keep chart edgeMap (field smallWord) incidence smaller_proper

def flags1 : ByteArray := ByteArray.mk #[
  0, 0, 0, 1, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 1, 1, 1, 0, 1, 1, 1, 0, 1, 1, 1, 0, 1, 1, 0, 1, 0
]

def output1 : ByteArray := ByteArray.mk #[
  0, 0, 2, 0, 3, 3, 0, 1, 3, 2, 0, 2, 1, 2, 1, 0, 3, 2, 3, 1, 1, 0, 3, 3, 2, 3, 0, 1, 2, 1, 3, 1,
  0, 2, 1, 1, 2, 3, 0, 2, 3, 2, 2, 0, 3, 1, 0, 1
]

theorem stage1 : Admitted RS keep (start) (field output1)
    .redBlue (selected flags1) := by decide +kernel

theorem proper1 : LocalProper RS keep (field output1) :=
  admitted_proper RS keep _ _ _ _ stage1 start_proper

theorem physical1 : PhysicalStage source source_valid keep
    (start) (field output1) .redBlue :=
  stage_physical source source_valid keep (start) (field output1)
    .redBlue (selected flags1) stage1

def flags2 : ByteArray := ByteArray.mk #[
  0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 1, 1, 0, 1, 0, 0, 0, 0, 1, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0
]

def output2 : ByteArray := ByteArray.mk #[
  0, 0, 2, 0, 1, 1, 0, 1, 3, 2, 0, 2, 3, 2, 3, 0, 1, 2, 3, 1, 1, 0, 3, 1, 2, 1, 0, 3, 2, 1, 3, 1,
  0, 2, 1, 3, 2, 1, 0, 2, 3, 2, 2, 0, 3, 1, 0, 1
]

theorem stage2 : Admitted RS keep (field output1) (field output2)
    .redPurple (selected flags2) := by decide +kernel

theorem proper2 : LocalProper RS keep (field output2) :=
  admitted_proper RS keep _ _ _ _ stage2 proper1

theorem physical2 : PhysicalStage source source_valid keep
    (field output1) (field output2) .redPurple :=
  stage_physical source source_valid keep (field output1) (field output2)
    .redPurple (selected flags2) stage2

def flags3 : ByteArray := ByteArray.mk #[
  0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 1, 1, 0, 0, 1, 1, 0, 1, 1, 1, 0, 1, 1, 0, 0, 1, 1, 0, 0, 0
]

def output3 : ByteArray := ByteArray.mk #[
  0, 0, 2, 0, 1, 2, 0, 1, 3, 1, 0, 2, 3, 1, 3, 0, 1, 2, 3, 2, 1, 0, 3, 2, 1, 2, 0, 3, 1, 2, 3, 1,
  0, 1, 2, 3, 1, 2, 0, 1, 3, 2, 1, 0, 3, 2, 0, 1
]

theorem stage3 : Admitted RS keep (field output2) (field output3)
    .redBlue (selected flags3) := by decide +kernel

theorem proper3 : LocalProper RS keep (field output3) :=
  admitted_proper RS keep _ _ _ _ stage3 proper2

theorem physical3 : PhysicalStage source source_valid keep
    (field output2) (field output3) .redBlue :=
  stage_physical source source_valid keep (field output2) (field output3)
    .redBlue (selected flags3) stage3

def reconstructedWord : ByteArray := ByteArray.mk #[
  3, 1, 2, 2, 1, 2, 3, 1, 3, 1, 3, 2, 3, 1, 3, 2, 1, 2, 3, 2, 1, 2, 3, 2, 1, 2, 3, 3, 1, 2, 3, 1,
  3, 1, 2, 3, 1, 2, 1, 1, 3, 2, 1, 2, 3, 2, 3, 1
]

theorem reconstructed_proper : StarProper source (fun _ => True) (field reconstructedWord) := by
  decide +kernel

theorem retained_reconstruction : Retains source keep (field output3)
    (field reconstructedWord) := by decide +kernel

def reconstructed : RS.EdgeColoring Color := colouringOfLocal RS
  (field reconstructedWord) (starProper_local source source_valid _ _ reconstructed_proper)

theorem reconstructed_tait : RS.IsTaitEdgeColoring reconstructed :=
  colouringOfLocal_tait RS _ (starProper_local source source_valid _ _ reconstructed_proper)

theorem strict_decrease : Fintype.card (Fin 20) < Fintype.card (Fin 32) :=
  literal_deletion_strict source small keep 6 chart embedding row ports literal_deletion

theorem repair_result :
    LiteralDeletion source small keep 6 chart embedding row ports ∧
    IncidencePullback source small keep chart edgeMap ∧
    (small.rotation small_valid).IsTaitEdgeColoring smallerColouring ∧
    LocalProper RS keep start ∧
    PhysicalStage source source_valid keep (start) (field output1) .redBlue ∧
    PhysicalStage source source_valid keep (field output1) (field output2) .redPurple ∧
    PhysicalStage source source_valid keep (field output2) (field output3) .redBlue ∧
    LocalProper RS keep (field output3) ∧
    Retains source keep (field output3) (field reconstructedWord) ∧
    RS.IsTaitEdgeColoring reconstructed ∧
    Fintype.card (Fin 20) < Fintype.card (Fin 32) :=
  ⟨literal_deletion, incidence, smaller_tait, start_proper, physical1, physical2, physical3, proper3, retained_reconstruction, reconstructed_tait, strict_decrease⟩

end Mettapedia.GraphTheory.FourColor.StoppedRowCommandConsumers.ChordedC32
