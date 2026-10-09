import Mettapedia.GraphTheory.FourColor.CubicRotationGeometryLabels
import Mettapedia.GraphTheory.FourColor.StoppedRowResidualRepair

/-! # Geometry of the literal large stopping-map deletion

The actual source and replacement retain their prescribed cyclic orders.
Compact face and parent charts establish connected, bridgeless, spherical
cubic geometry and five-or-six facial boundaries for both maps. This closes
the induction-class obligation for the literal operation, independently of
its supplied repair history. Universal repair is not asserted here.
-/

namespace Mettapedia.GraphTheory.FourColor.StoppedRowResidualGeometry

open CubicRotationByteCertificate CubicRotationGeometryLabels
open GoertzelV24FaceDualConnectedness GoertzelV24FaceOrbitIncidence
open GoertzelV24FaceOrbitPartitionBridge GoertzelV24OrbitFaceCurvatureBulk
open GoertzelV24TwoEdgeCutMinimality StoppedRowCommandCheck

set_option maxRecDepth 100000
set_option maxHeartbeats 20000000

namespace Source

abbrev code := StoppedRowCommandConsumers.Residual228.source
abbrev valid := StoppedRowCommandConsumers.Residual228.source_valid
abbrev RS := code.rotation valid

def faceWord : ByteArray := ByteArray.mk #[
  0, 1, 2, 1, 0, 3, 0, 2, 4, 0, 4, 5, 3, 0, 6, 0, 5, 6, 2, 1, 7, 7, 1, 8, 2, 7, 9, 7, 8, 10, 7, 10,
  11, 9, 7, 11, 1, 3, 12, 8, 1, 12, 13, 12, 14, 8, 12, 13, 12, 3, 14, 4, 2, 15, 2, 9, 15, 4, 15, 16, 16, 15, 17, 17,
  15, 18, 15, 9, 18, 5, 4, 19, 4, 16, 19, 19, 16, 20, 19, 20, 21, 19, 21, 22, 5, 19, 22, 16, 17, 23, 20, 16, 23, 20, 23, 24,
  24, 23, 25, 23, 17, 25, 21, 20, 26, 20, 24, 26, 26, 24, 27, 26, 27, 28, 26, 28, 29, 21, 26, 29, 24, 25, 30, 27, 24, 30, 27, 30,
  31, 31, 30, 32, 30, 25, 33, 32, 30, 33, 28, 27, 34, 27, 31, 34, 34, 31, 35, 34, 35, 36, 34, 36, 37, 28, 34, 37, 31, 32, 38, 35,
  31, 38, 35, 38, 39, 39, 38, 40, 38, 32, 41, 40, 38, 41, 36, 35, 42, 35, 39, 42, 42, 39, 43, 42, 43, 44, 36, 42, 44, 39, 40, 45,
  43, 39, 45, 43, 45, 46, 46, 45, 47, 45, 40, 48, 47, 45, 48, 44, 43, 49, 43, 46, 49, 49, 46, 50, 49, 50, 51, 49, 51, 52, 44, 49,
  52, 46, 47, 53, 50, 46, 53, 50, 53, 54, 54, 53, 55, 53, 47, 56, 55, 53, 56, 51, 50, 57, 50, 54, 57, 57, 54, 58, 57, 58, 59, 57,
  59, 60, 51, 57, 60, 54, 55, 61, 58, 54, 61, 58, 61, 62, 62, 61, 63, 61, 55, 63, 59, 58, 64, 58, 62, 64, 64, 62, 65, 64, 65, 66,
  64, 66, 67, 59, 64, 67, 62, 63, 68, 65, 62, 68, 65, 68, 69, 69, 68, 70, 68, 63, 71, 70, 68, 71, 13, 14, 72, 66, 65, 72, 65, 69,
  72, 13, 72, 69, 72, 14, 73, 66, 72, 73, 10, 8, 74, 8, 13, 74, 69, 70, 74, 13, 69, 74, 74, 70, 75, 10, 74, 75, 3, 6, 76, 14,
  3, 76, 73, 14, 76, 73, 76, 77, 76, 6, 78, 77, 76, 78, 67, 66, 79, 66, 73, 79, 73, 77, 79, 67, 79, 80, 79, 77, 80, 60, 59, 81,
  59, 67, 81, 67, 80, 81, 60, 81, 82, 81, 80, 83, 82, 81, 83, 52, 51, 84, 51, 60, 84, 60, 82, 84, 52, 84, 85, 84, 82, 85, 37, 36,
  86, 36, 44, 86, 44, 52, 86, 52, 85, 86, 37, 86, 87, 86, 85, 87, 29, 28, 88, 28, 37, 88, 37, 87, 88, 29, 88, 89, 88, 87, 89, 22,
  21, 90, 21, 29, 90, 29, 89, 90, 22, 90, 91, 91, 90, 92, 90, 89, 92, 6, 5, 93, 5, 22, 93, 78, 6, 93, 22, 91, 93, 78, 93, 91,
  77, 78, 94, 80, 77, 94, 83, 80, 94, 91, 92, 94, 78, 91, 94, 83, 94, 92, 82, 83, 95, 85, 82, 95, 87, 85, 95, 89, 87, 95, 92, 89,
  95, 83, 92, 95, 17, 18, 96, 25, 17, 96, 33, 25, 96, 33, 96, 97, 96, 18, 98, 97, 96, 98, 32, 33, 99, 41, 32, 99, 33, 97, 99, 41,
  99, 100, 99, 97, 100, 40, 41, 101, 48, 40, 101, 41, 100, 101, 48, 101, 102, 101, 100, 103, 102, 101, 103, 47, 48, 104, 56, 47, 104, 48, 102, 104,
  56, 104, 105, 104, 102, 105, 55, 56, 106, 63, 55, 106, 71, 63, 106, 56, 105, 106, 71, 106, 107, 106, 105, 107, 70, 71, 108, 75, 70, 108, 71, 107,
  108, 75, 108, 109, 108, 107, 109, 11, 10, 110, 10, 75, 110, 75, 109, 110, 11, 110, 111, 111, 110, 112, 110, 109, 112, 9, 11, 113, 18, 9, 113, 98,
  18, 113, 11, 111, 113, 98, 113, 111, 97, 98, 114, 100, 97, 114, 103, 100, 114, 111, 112, 114, 98, 111, 114, 103, 114, 112, 102, 103, 115, 105, 102, 115,
  107, 105, 115, 109, 107, 115, 112, 109, 115, 103, 112, 115
]

def representativesPage0 : ByteArray := ByteArray.mk #[
  0, 0, 1, 0, 2, 0, 5, 0, 8, 0, 11, 0, 14, 0, 20, 0, 23, 0, 26, 0, 29, 0, 32, 0, 38, 0, 42, 0, 44, 0, 53, 0,
  59, 0, 62, 0, 65, 0, 71, 0, 77, 0, 80, 0, 83, 0, 89, 0, 95, 0, 98, 0, 104, 0, 110, 0, 113, 0, 116, 0, 122, 0, 128, 0,
  131, 0, 134, 0, 140, 0, 146, 0, 149, 0, 152, 0, 158, 0, 164, 0, 167, 0, 170, 0, 176, 0, 182, 0, 185, 0, 191, 0, 197, 0, 200, 0,
  203, 0, 209, 0, 215, 0, 218, 0, 221, 0, 227, 0, 233, 0, 236, 0, 239, 0, 245, 0, 251, 0, 254, 0, 1, 1, 7, 1, 13, 1, 16, 1
]

def representativesPage1 : ByteArray := ByteArray.mk #[
  22, 1, 28, 1, 31, 1, 34, 1, 40, 1, 46, 1, 49, 1, 52, 1, 58, 1, 70, 1, 76, 1, 88, 1, 94, 1, 103, 1, 106, 1, 112, 1,
  121, 1, 127, 1, 136, 1, 139, 1, 145, 1, 154, 1, 160, 1, 172, 1, 178, 1, 187, 1, 193, 1, 202, 1, 205, 1, 211, 1, 226, 1, 244, 1,
  6, 2, 15, 2, 18, 2, 24, 2, 33, 2, 39, 2, 48, 2, 51, 2, 57, 2, 66, 2, 72, 2, 84, 2, 90, 2, 99, 2, 105, 2, 114, 2,
  117, 2, 123, 2, 138, 2, 156, 2
]

def representatives : Table where
  size := 116
  pages p := match p with
    | 0 => representativesPage0
    | 1 => representativesPage1
    | _ => ByteArray.empty

def rankWord : ByteArray := ByteArray.mk #[
  0, 1, 1, 2, 2, 3, 1, 2, 2, 3, 4, 3, 2, 3, 4, 4, 3, 2, 3, 3, 4, 5, 4, 3, 4, 5, 6, 5, 4, 5, 6, 7,
  7, 6, 7, 8, 9, 10, 9, 8, 8, 9, 10, 11, 9, 10, 11, 11, 12, 13, 13, 12, 12, 13, 14, 15, 13, 14, 14, 15, 16, 16, 15, 16,
  17, 18, 17, 15, 16, 17, 18, 17, 16, 15, 16, 16, 16, 15, 14, 15, 14, 15, 15, 14, 13, 13, 14, 13, 13, 12, 11, 12, 12, 11, 10, 9,
  10, 11, 10, 9, 8, 8, 10, 9, 5, 8, 7, 6, 6, 7, 4, 5, 7, 6, 6, 5, 3, 4, 5, 6, 4, 5, 9, 8, 7, 9, 8, 12,
  11, 10, 11, 9, 10, 14, 13, 12, 14, 13, 13, 14, 15, 14, 12, 13, 10, 11, 11, 9, 10, 6, 7, 8, 7, 8, 9, 4, 5, 5, 6, 6,
  6, 7, 8, 8, 7, 9, 11, 12, 12, 11, 10, 10, 6, 7, 8, 9, 7, 8, 11, 12, 10, 11, 10, 13, 14, 12, 13, 11, 12, 15, 14, 14,
  13, 13, 13, 12, 11, 12, 10, 11, 8, 7, 9, 8, 9, 5, 6, 7, 6, 7, 8, 4, 5, 6, 5, 6, 8, 9, 10, 8, 7, 9, 11, 12,
  11, 10, 9, 10
]

def parentSlotWord : ByteArray := ByteArray.mk #[
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0,
  1, 0, 0, 0, 0, 0, 2, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 2, 0, 0,
  0, 0, 1, 1, 1, 0, 1, 1, 1, 1, 1, 1, 2, 1, 2, 1, 2, 2, 1, 1, 1, 1, 1, 1, 2, 1, 2, 2, 1, 1, 1, 1,
  0, 1, 2, 2, 2, 2, 2, 0, 0, 1, 1, 0, 0, 1, 0, 0, 1, 2, 2, 0, 0, 0, 1, 0, 0, 1, 1, 0, 0, 1, 0, 1,
  1, 0, 1, 1, 1, 1, 1, 0, 1, 0, 2, 2, 1, 1, 2, 1, 0, 2, 1, 2, 2, 0, 2, 2, 0, 0, 0, 0, 0, 0, 2, 0,
  0, 1, 1, 2, 0, 0, 0, 1, 2, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 1, 0, 1, 1, 1, 1, 0, 1, 1, 1, 1, 2, 0,
  2, 1, 1, 2, 0, 1, 2, 2, 2, 0, 2, 0, 2, 0, 0, 2, 0, 0, 0, 0, 0, 1, 2, 1, 1, 1, 1, 0, 0, 1, 1, 1,
  2, 0, 0, 0
]

def faceLabel (d : RS.D) : Fin 116 :=
  Fin.ofNat 116 ((faceWord.get! (index d)).toNat)

def faceRepresentative (f : Fin 116) : RS.D :=
  position 228 (representatives.read f.val)

theorem faces_checked :
    (∀ d, faceLabel (RS.phi d) = faceLabel d) ∧
      (∀ f, faceLabel (faceRepresentative f) = f) ∧
      (∀ d, ∃ n : Fin 6, (RS.phi ^ n.val) d = faceRepresentative (faceLabel d)) ∧
      (∀ d, faceLabel d ≠ faceLabel (RS.alpha d)) := by
  decide +kernel

def reading : FaceReading RS 116 where
  label := faceLabel
  representative := faceRepresentative
  invariant := faces_checked.1
  represented := faces_checked.2.1
  inOrbit d := by
    obtain ⟨n, hn⟩ := faces_checked.2.2.1 d
    exact ⟨(n.val : Int), by simpa only [zpow_natCast] using hn⟩
  separated := faces_checked.2.2.2

def parentSlot (v : Fin 228) : Fin 3 :=
  Fin.ofNat 3 ((parentSlotWord.get! v.val).toNat)

def rank (v : Fin 228) : Nat := (rankWord.get! v.val).toNat

theorem parent_checked : ∀ v : Fin 228, v ≠ 0 →
    rank (RS.vertOf (RS.alpha (v, parentSlot v))) < rank v := by
  decide +kernel

theorem connected : (rotationPrimalGraph RS).Connected :=
  connected_of_rank RS 0 (fun v => (v, parentSlot v)) (fun _ => rfl) rank parent_checked

theorem face_count : Fintype.card (OrbitFace RS) = 116 := reading.face_count

theorem euler :
    (Fintype.card (Fin 228) : Int) - Fintype.card (Fin 342) +
      Fintype.card (OrbitFace RS) = 2 := by
  rw [face_count]
  norm_num

theorem map_class : BridgelessSphericalCubicMapData RS := {
  spherical := { cubic := code.cubic valid, euler := euler }
  primalConnected := connected
  vertexRotationCyclic := code_rotationCyclic code valid
  edgeBridgeFree := reading.bridgeFree }

theorem face_sizes_checked : ∀ f : Fin 116,
    (Finset.univ.filter (fun d : RS.D => faceLabel d = f)).card = 5 ∨
      (Finset.univ.filter (fun d : RS.D => faceLabel d = f)).card = 6 := by
  decide +kernel

theorem fullerene : OrbitFaceFullerene RS := reading.fullerene face_sizes_checked

end Source

namespace Smaller

abbrev code := StoppedRowCommandConsumers.Residual228.small
abbrev valid := StoppedRowCommandConsumers.Residual228.small_valid
abbrev RS := code.rotation valid

def faceWord : ByteArray := ByteArray.mk #[
  0, 1, 2, 3, 0, 4, 0, 2, 4, 5, 1, 6, 6, 1, 7, 5, 6, 8, 6, 7, 9, 6, 9, 10, 8, 6, 10, 7, 1, 0, 7, 0,
  3, 5, 8, 11, 12, 11, 13, 11, 8, 13, 2, 1, 14, 1, 5, 14, 14, 5, 15, 14, 15, 16, 14, 16, 17, 2, 14, 17, 15, 5, 11, 15,
  11, 12, 16, 15, 18, 15, 12, 18, 18, 12, 19, 18, 19, 20, 18, 20, 21, 16, 18, 21, 22, 23, 24, 23, 19, 25, 24, 23, 25, 20, 19, 23,
  23, 22, 26, 20, 23, 26, 22, 24, 27, 28, 22, 27, 28, 27, 29, 29, 27, 30, 27, 24, 31, 30, 27, 31, 28, 29, 32, 32, 29, 33, 29, 30,
  34, 33, 29, 34, 33, 34, 35, 35, 34, 36, 34, 30, 37, 36, 34, 37, 32, 33, 38, 32, 38, 39, 28, 32, 39, 35, 36, 40, 40, 36, 41, 42,
  40, 41, 38, 33, 43, 33, 35, 43, 43, 35, 44, 43, 44, 45, 43, 45, 46, 38, 43, 46, 44, 35, 40, 44, 40, 42, 45, 44, 47, 44, 42, 47,
  47, 42, 48, 47, 48, 49, 47, 49, 50, 45, 47, 50, 51, 52, 53, 52, 48, 54, 53, 52, 54, 49, 48, 52, 52, 51, 55, 49, 52, 55, 9, 7,
  56, 7, 3, 56, 51, 53, 56, 3, 51, 56, 56, 53, 57, 9, 56, 57, 3, 4, 58, 51, 3, 58, 55, 51, 58, 55, 58, 59, 58, 4, 60, 59,
  58, 60, 50, 49, 61, 49, 55, 61, 55, 59, 61, 50, 61, 62, 61, 59, 62, 46, 45, 63, 45, 50, 63, 50, 62, 63, 46, 63, 64, 63, 62, 65,
  64, 63, 65, 39, 38, 66, 38, 46, 66, 46, 64, 66, 39, 66, 67, 66, 64, 67, 26, 22, 68, 22, 28, 68, 28, 39, 68, 39, 67, 68, 26, 68,
  69, 68, 67, 69, 21, 20, 70, 20, 26, 70, 26, 69, 70, 21, 70, 71, 70, 69, 71, 17, 16, 72, 16, 21, 72, 21, 71, 72, 17, 72, 73, 73,
  72, 74, 72, 71, 74, 4, 2, 75, 2, 17, 75, 60, 4, 75, 17, 73, 75, 60, 75, 73, 59, 60, 76, 62, 59, 76, 65, 62, 76, 73, 74, 76,
  60, 73, 76, 65, 76, 74, 64, 65, 77, 67, 64, 77, 69, 67, 77, 71, 69, 77, 74, 71, 77, 65, 74, 77, 12, 13, 78, 19, 12, 78, 25, 19,
  78, 25, 78, 79, 78, 13, 80, 79, 78, 80, 24, 25, 81, 31, 24, 81, 25, 79, 81, 31, 81, 82, 81, 79, 82, 30, 31, 83, 37, 30, 83, 31,
  82, 83, 37, 83, 84, 83, 82, 85, 84, 83, 85, 36, 37, 86, 41, 36, 86, 37, 84, 86, 41, 86, 87, 86, 84, 87, 42, 41, 88, 48, 42, 88,
  54, 48, 88, 41, 87, 88, 54, 88, 89, 88, 87, 89, 53, 54, 90, 57, 53, 90, 54, 89, 90, 57, 90, 91, 90, 89, 91, 10, 9, 92, 9, 57,
  92, 57, 91, 92, 10, 92, 93, 93, 92, 94, 92, 91, 94, 8, 10, 95, 13, 8, 95, 80, 13, 95, 10, 93, 95, 80, 95, 93, 79, 80, 96, 82,
  79, 96, 85, 82, 96, 93, 94, 96, 80, 93, 96, 85, 96, 94, 84, 85, 97, 87, 84, 97, 89, 87, 97, 91, 89, 97, 94, 91, 97, 85, 94, 97
]

def representativesPage0 : ByteArray := ByteArray.mk #[
  0, 0, 1, 0, 2, 0, 3, 0, 5, 0, 9, 0, 11, 0, 14, 0, 17, 0, 20, 0, 23, 0, 35, 0, 36, 0, 38, 0, 44, 0, 50, 0,
  53, 0, 56, 0, 68, 0, 74, 0, 77, 0, 80, 0, 84, 0, 85, 0, 86, 0, 89, 0, 98, 0, 104, 0, 105, 0, 110, 0, 113, 0, 116, 0,
  122, 0, 125, 0, 128, 0, 134, 0, 137, 0, 140, 0, 146, 0, 149, 0, 155, 0, 158, 0, 159, 0, 164, 0, 170, 0, 173, 0, 176, 0, 188, 0,
  194, 0, 197, 0, 200, 0, 204, 0, 205, 0, 206, 0, 209, 0, 218, 0, 224, 0, 236, 0, 242, 0, 251, 0, 254, 0, 4, 1, 13, 1, 19, 1
]

def representativesPage1 : ByteArray := ByteArray.mk #[
  28, 1, 31, 1, 37, 1, 46, 1, 52, 1, 64, 1, 70, 1, 79, 1, 85, 1, 94, 1, 97, 1, 103, 1, 118, 1, 136, 1, 154, 1, 163, 1,
  166, 1, 172, 1, 181, 1, 187, 1, 196, 1, 199, 1, 205, 1, 214, 1, 220, 1, 232, 1, 238, 1, 247, 1, 253, 1, 6, 2, 9, 2, 15, 2,
  30, 2, 48, 2
]

def representatives : Table where
  size := 98
  pages p := match p with
    | 0 => representativesPage0
    | 1 => representativesPage1
    | _ => ByteArray.empty

def rankWord : ByteArray := ByteArray.mk #[
  0, 2, 1, 3, 2, 4, 3, 4, 5, 1, 2, 5, 6, 6, 1, 2, 3, 4, 3, 2, 4, 5, 5, 6, 7, 8, 7, 6, 12, 10, 11, 9,
  11, 10, 13, 13, 14, 15, 14, 14, 15, 16, 16, 17, 16, 15, 15, 16, 15, 14, 14, 14, 13, 12, 15, 15, 14, 13, 13, 14, 13, 12, 12, 11,
  10, 9, 10, 11, 6, 8, 7, 8, 6, 7, 4, 3, 5, 4, 6, 5, 3, 4, 5, 6, 4, 5, 9, 8, 7, 9, 8, 12, 11, 10, 11, 9,
  10, 13, 13, 12, 12, 11, 11, 12, 13, 12, 10, 11, 8, 9, 9, 7, 8, 4, 5, 6, 5, 6, 7, 2, 3, 3, 4, 4, 6, 7, 8, 6,
  5, 7, 9, 10, 10, 9, 8, 8, 7, 8, 9, 10, 8, 9, 12, 13, 11, 13, 12, 13, 14, 12, 13, 11, 12, 15, 14, 14, 13, 13, 11, 10,
  9, 12, 10, 11, 8, 7, 9, 8, 9, 5, 6, 7, 6, 7, 8, 6, 7, 8, 7, 8, 10, 11, 10, 8, 9, 9, 11, 12, 11, 10, 9, 10
]

def parentSlotWord : ByteArray := ByteArray.mk #[
  0, 1, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 2, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 1, 0,
  2, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 1, 2, 1, 0, 2, 1, 2, 1, 2, 2, 2, 1, 1, 1, 1, 1, 2, 2, 1, 1,
  2, 1, 0, 1, 2, 2, 0, 2, 1, 1, 0, 0, 2, 2, 0, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 1, 0, 1, 1, 0, 1, 1,
  1, 2, 1, 0, 1, 1, 2, 2, 1, 1, 2, 1, 0, 2, 1, 2, 2, 0, 2, 2, 0, 0, 0, 0, 0, 1, 2, 0, 0, 1, 1, 2,
  0, 1, 1, 1, 2, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 1, 0, 1, 0, 1, 1, 1, 1, 1, 1, 1, 0, 0, 2, 1, 2, 2,
  0, 1, 0, 2, 0, 0, 2, 0, 2, 0, 0, 2, 0, 0, 0, 0, 0, 1, 0, 1, 0, 1, 2, 0, 0, 1, 1, 1, 2, 0, 0, 0
]

def faceLabel (d : RS.D) : Fin 98 :=
  Fin.ofNat 98 ((faceWord.get! (index d)).toNat)

def faceRepresentative (f : Fin 98) : RS.D :=
  position 192 (representatives.read f.val)

theorem faces_checked :
    (∀ d, faceLabel (RS.phi d) = faceLabel d) ∧
      (∀ f, faceLabel (faceRepresentative f) = f) ∧
      (∀ d, ∃ n : Fin 6, (RS.phi ^ n.val) d = faceRepresentative (faceLabel d)) ∧
      (∀ d, faceLabel d ≠ faceLabel (RS.alpha d)) := by
  decide +kernel

def reading : FaceReading RS 98 where
  label := faceLabel
  representative := faceRepresentative
  invariant := faces_checked.1
  represented := faces_checked.2.1
  inOrbit d := by
    obtain ⟨n, hn⟩ := faces_checked.2.2.1 d
    exact ⟨(n.val : Int), by simpa only [zpow_natCast] using hn⟩
  separated := faces_checked.2.2.2

def parentSlot (v : Fin 192) : Fin 3 :=
  Fin.ofNat 3 ((parentSlotWord.get! v.val).toNat)

def rank (v : Fin 192) : Nat := (rankWord.get! v.val).toNat

theorem parent_checked : ∀ v : Fin 192, v ≠ 0 →
    rank (RS.vertOf (RS.alpha (v, parentSlot v))) < rank v := by
  decide +kernel

theorem connected : (rotationPrimalGraph RS).Connected :=
  connected_of_rank RS 0 (fun v => (v, parentSlot v)) (fun _ => rfl) rank parent_checked

theorem face_count : Fintype.card (OrbitFace RS) = 98 := reading.face_count

theorem euler :
    (Fintype.card (Fin 192) : Int) - Fintype.card (Fin 288) +
      Fintype.card (OrbitFace RS) = 2 := by
  rw [face_count]
  norm_num

theorem map_class : BridgelessSphericalCubicMapData RS := {
  spherical := { cubic := code.cubic valid, euler := euler }
  primalConnected := connected
  vertexRotationCyclic := code_rotationCyclic code valid
  edgeBridgeFree := reading.bridgeFree }

theorem face_sizes_checked : ∀ f : Fin 98,
    (Finset.univ.filter (fun d : RS.D => faceLabel d = f)).card = 5 ∨
      (Finset.univ.filter (fun d : RS.D => faceLabel d = f)).card = 6 := by
  decide +kernel

theorem fullerene : OrbitFaceFullerene RS := reading.fullerene face_sizes_checked

end Smaller

/-- The same literal operation and original incidences now have proved
induction geometry on both sides. No colouring or useful repair is assumed. -/
theorem literal_class_preservation :
    LiteralDeletion StoppedRowCommandConsumers.Residual228.source
      StoppedRowCommandConsumers.Residual228.small
      StoppedRowCommandConsumers.Residual228.keep 18
      StoppedRowCommandConsumers.Residual228.chart
      StoppedRowCommandConsumers.Residual228.embedding
      StoppedRowCommandConsumers.Residual228.row
      StoppedRowCommandConsumers.Residual228.ports ∧
    BridgelessSphericalCubicMapData Source.RS ∧
    BridgelessSphericalCubicMapData Smaller.RS ∧
    OrbitFaceFullerene Source.RS ∧ OrbitFaceFullerene Smaller.RS ∧
    Fintype.card (Fin 192) < Fintype.card (Fin 228) :=
  ⟨StoppedRowCommandConsumers.Residual228.literal_deletion,
    Source.map_class, Smaller.map_class, Source.fullerene, Smaller.fullerene,
    StoppedRowCommandConsumers.Residual228.strict_decrease⟩

end Mettapedia.GraphTheory.FourColor.StoppedRowResidualGeometry
