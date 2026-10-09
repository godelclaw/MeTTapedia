import MettapediaFourColor.AnnularFoldGeometry
import MettapediaFourColor.GraphTriangulationEuler
import MettapediaFourColor.GraphRotationRows
import Mettapedia.GraphTheory.FourColor.StoppedCapDuals

/-! # Spherical geometry of the first grown stopping cap

The original fifty-eight cap face vertices retain all original adjacencies.
Eighteen new annular vertices form its outer rim. A coned rim supplies the
spherical collar used by the structural identification selector. The charts
describe geometry, not colouring witnesses or successful histories.
-/

namespace FourColor.GrownCapGeometry

open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open Mettapedia.GraphTheory.FourColor.CubicRotationByteCertificate
open Mettapedia.GraphTheory.Kempe.AnnularFoldSelection
open Mettapedia.GraphTheory.FourColor.KempeChainCertificate

set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

def degreeWordPage0 : ByteArray := ByteArray.mk #[
  5, 0, 6, 0, 6, 0, 6, 0, 6, 0, 6, 0, 6, 0, 6, 0, 6, 0, 6, 0, 6, 0, 6, 0, 6, 0, 6, 0, 5, 0, 6, 0,
  6, 0, 6, 0, 6, 0, 6, 0, 6, 0, 6, 0, 6, 0, 6, 0, 6, 0, 5, 0, 6, 0, 6, 0, 6, 0, 6, 0, 6, 0, 5, 0,
  6, 0, 6, 0, 6, 0, 6, 0, 6, 0, 6, 0, 5, 0, 6, 0, 6, 0, 6, 0, 6, 0, 5, 0, 6, 0, 6, 0, 6, 0, 6, 0,
  6, 0, 6, 0, 6, 0, 6, 0, 6, 0, 6, 0, 6, 0, 6, 0, 6, 0, 6, 0, 5, 0, 5, 0, 5, 0, 5, 0, 5, 0, 5, 0
]

def degreeWordPage1 : ByteArray := ByteArray.mk #[
  5, 0, 5, 0, 5, 0, 5, 0, 5, 0, 5, 0, 5, 0, 5, 0, 5, 0, 5, 0, 5, 0, 5, 0, 18, 0
]

def degreeWord : Table where
  size := 77
  pages p := match p with
    | 0 => degreeWordPage0
    | 1 => degreeWordPage1
    | _ => ByteArray.empty

def starWordPage0 : ByteArray := ByteArray.mk #[
  3, 0, 60, 0, 59, 0, 1, 0, 4, 0, 255, 0, 255, 0, 255, 0, 255, 0, 255, 0, 255, 0, 255, 0, 255, 0, 255, 0, 255, 0, 255, 0,
  255, 0, 255, 0, 2, 0, 5, 0, 4, 0, 0, 0, 59, 0, 58, 0, 255, 0, 255, 0, 255, 0, 255, 0, 255, 0, 255, 0, 255, 0, 255, 0,
  255, 0, 255, 0, 255, 0, 255, 0, 1, 0, 58, 0, 75, 0, 6, 0, 7, 0, 5, 0, 255, 0, 255, 0, 255, 0, 255, 0, 255, 0, 255, 0,
  255, 0, 255, 0, 255, 0, 255, 0, 255, 0, 255, 0, 34, 0, 61, 0, 60, 0, 0, 0, 4, 0, 35, 0, 255, 0, 255, 0, 255, 0, 255, 0
]

def starWordPage1 : ByteArray := ByteArray.mk #[
  255, 0, 255, 0, 255, 0, 255, 0, 255, 0, 255, 0, 255, 0, 255, 0, 5, 0, 36, 0, 35, 0, 3, 0, 0, 0, 1, 0, 255, 0, 255, 0,
  255, 0, 255, 0, 255, 0, 255, 0, 255, 0, 255, 0, 255, 0, 255, 0, 255, 0, 255, 0, 1, 0, 2, 0, 7, 0, 37, 0, 36, 0, 4, 0,
  255, 0, 255, 0, 255, 0, 255, 0, 255, 0, 255, 0, 255, 0, 255, 0, 255, 0, 255, 0, 255, 0, 255, 0, 7, 0, 2, 0, 75, 0, 74, 0,
  8, 0, 9, 0, 255, 0, 255, 0, 255, 0, 255, 0, 255, 0, 255, 0, 255, 0, 255, 0, 255, 0, 255, 0, 255, 0, 255, 0, 37, 0, 5, 0
]

def starWordPage2 : ByteArray := ByteArray.mk #[
  2, 0, 6, 0, 9, 0, 38, 0, 255, 0, 255, 0, 255, 0, 255, 0, 255, 0, 255, 0, 255, 0, 255, 0, 255, 0, 255, 0, 255, 0, 255, 0,
  6, 0, 74, 0, 73, 0, 10, 0, 20, 0, 9, 0, 255, 0, 255, 0, 255, 0, 255, 0, 255, 0, 255, 0, 255, 0, 255, 0, 255, 0, 255, 0,
  255, 0, 255, 0, 8, 0, 20, 0, 45, 0, 38, 0, 7, 0, 6, 0, 255, 0, 255, 0, 255, 0, 255, 0, 255, 0, 255, 0, 255, 0, 255, 0,
  255, 0, 255, 0, 255, 0, 255, 0, 20, 0, 8, 0, 73, 0, 72, 0, 11, 0, 19, 0, 255, 0, 255, 0, 255, 0, 255, 0, 255, 0, 255, 0
]

def starWordPage3 : ByteArray := ByteArray.mk #[
  255, 0, 255, 0, 255, 0, 255, 0, 255, 0, 255, 0, 10, 0, 72, 0, 71, 0, 12, 0, 18, 0, 19, 0, 255, 0, 255, 0, 255, 0, 255, 0,
  255, 0, 255, 0, 255, 0, 255, 0, 255, 0, 255, 0, 255, 0, 255, 0, 11, 0, 71, 0, 70, 0, 13, 0, 17, 0, 18, 0, 255, 0, 255, 0,
  255, 0, 255, 0, 255, 0, 255, 0, 255, 0, 255, 0, 255, 0, 255, 0, 255, 0, 255, 0, 70, 0, 69, 0, 14, 0, 16, 0, 17, 0, 12, 0,
  255, 0, 255, 0, 255, 0, 255, 0, 255, 0, 255, 0, 255, 0, 255, 0, 255, 0, 255, 0, 255, 0, 255, 0, 15, 0, 16, 0, 13, 0, 69, 0
]

def starWordPage4 : ByteArray := ByteArray.mk #[
  68, 0, 255, 0, 255, 0, 255, 0, 255, 0, 255, 0, 255, 0, 255, 0, 255, 0, 255, 0, 255, 0, 255, 0, 255, 0, 255, 0, 22, 0, 16, 0,
  14, 0, 68, 0, 67, 0, 21, 0, 255, 0, 255, 0, 255, 0, 255, 0, 255, 0, 255, 0, 255, 0, 255, 0, 255, 0, 255, 0, 255, 0, 255, 0,
  17, 0, 13, 0, 14, 0, 15, 0, 22, 0, 23, 0, 255, 0, 255, 0, 255, 0, 255, 0, 255, 0, 255, 0, 255, 0, 255, 0, 255, 0, 255, 0,
  255, 0, 255, 0, 13, 0, 16, 0, 23, 0, 24, 0, 18, 0, 12, 0, 255, 0, 255, 0, 255, 0, 255, 0, 255, 0, 255, 0, 255, 0, 255, 0
]

def starWordPage5 : ByteArray := ByteArray.mk #[
  255, 0, 255, 0, 255, 0, 255, 0, 12, 0, 17, 0, 24, 0, 25, 0, 19, 0, 11, 0, 255, 0, 255, 0, 255, 0, 255, 0, 255, 0, 255, 0,
  255, 0, 255, 0, 255, 0, 255, 0, 255, 0, 255, 0, 18, 0, 25, 0, 44, 0, 20, 0, 10, 0, 11, 0, 255, 0, 255, 0, 255, 0, 255, 0,
  255, 0, 255, 0, 255, 0, 255, 0, 255, 0, 255, 0, 255, 0, 255, 0, 9, 0, 8, 0, 10, 0, 19, 0, 44, 0, 45, 0, 255, 0, 255, 0,
  255, 0, 255, 0, 255, 0, 255, 0, 255, 0, 255, 0, 255, 0, 255, 0, 255, 0, 255, 0, 67, 0, 66, 0, 26, 0, 27, 0, 22, 0, 15, 0
]

def starWordPage6 : ByteArray := ByteArray.mk #[
  255, 0, 255, 0, 255, 0, 255, 0, 255, 0, 255, 0, 255, 0, 255, 0, 255, 0, 255, 0, 255, 0, 255, 0, 28, 0, 23, 0, 16, 0, 15, 0,
  21, 0, 27, 0, 255, 0, 255, 0, 255, 0, 255, 0, 255, 0, 255, 0, 255, 0, 255, 0, 255, 0, 255, 0, 255, 0, 255, 0, 16, 0, 22, 0,
  28, 0, 47, 0, 24, 0, 17, 0, 255, 0, 255, 0, 255, 0, 255, 0, 255, 0, 255, 0, 255, 0, 255, 0, 255, 0, 255, 0, 255, 0, 255, 0,
  23, 0, 47, 0, 46, 0, 25, 0, 18, 0, 17, 0, 255, 0, 255, 0, 255, 0, 255, 0, 255, 0, 255, 0, 255, 0, 255, 0, 255, 0, 255, 0
]

def starWordPage7 : ByteArray := ByteArray.mk #[
  255, 0, 255, 0, 24, 0, 46, 0, 44, 0, 19, 0, 18, 0, 255, 0, 255, 0, 255, 0, 255, 0, 255, 0, 255, 0, 255, 0, 255, 0, 255, 0,
  255, 0, 255, 0, 255, 0, 255, 0, 27, 0, 21, 0, 66, 0, 65, 0, 29, 0, 30, 0, 255, 0, 255, 0, 255, 0, 255, 0, 255, 0, 255, 0,
  255, 0, 255, 0, 255, 0, 255, 0, 255, 0, 255, 0, 21, 0, 26, 0, 30, 0, 31, 0, 28, 0, 22, 0, 255, 0, 255, 0, 255, 0, 255, 0,
  255, 0, 255, 0, 255, 0, 255, 0, 255, 0, 255, 0, 255, 0, 255, 0, 47, 0, 23, 0, 22, 0, 27, 0, 31, 0, 48, 0, 255, 0, 255, 0
]

def starWordPage8 : ByteArray := ByteArray.mk #[
  255, 0, 255, 0, 255, 0, 255, 0, 255, 0, 255, 0, 255, 0, 255, 0, 255, 0, 255, 0, 30, 0, 26, 0, 65, 0, 64, 0, 32, 0, 41, 0,
  255, 0, 255, 0, 255, 0, 255, 0, 255, 0, 255, 0, 255, 0, 255, 0, 255, 0, 255, 0, 255, 0, 255, 0, 26, 0, 29, 0, 41, 0, 49, 0,
  31, 0, 27, 0, 255, 0, 255, 0, 255, 0, 255, 0, 255, 0, 255, 0, 255, 0, 255, 0, 255, 0, 255, 0, 255, 0, 255, 0, 48, 0, 28, 0,
  27, 0, 30, 0, 49, 0, 255, 0, 255, 0, 255, 0, 255, 0, 255, 0, 255, 0, 255, 0, 255, 0, 255, 0, 255, 0, 255, 0, 255, 0, 255, 0
]

def starWordPage9 : ByteArray := ByteArray.mk #[
  41, 0, 29, 0, 64, 0, 63, 0, 33, 0, 40, 0, 255, 0, 255, 0, 255, 0, 255, 0, 255, 0, 255, 0, 255, 0, 255, 0, 255, 0, 255, 0,
  255, 0, 255, 0, 32, 0, 63, 0, 62, 0, 34, 0, 39, 0, 40, 0, 255, 0, 255, 0, 255, 0, 255, 0, 255, 0, 255, 0, 255, 0, 255, 0,
  255, 0, 255, 0, 255, 0, 255, 0, 39, 0, 33, 0, 62, 0, 61, 0, 3, 0, 35, 0, 255, 0, 255, 0, 255, 0, 255, 0, 255, 0, 255, 0,
  255, 0, 255, 0, 255, 0, 255, 0, 255, 0, 255, 0, 3, 0, 4, 0, 36, 0, 42, 0, 39, 0, 34, 0, 255, 0, 255, 0, 255, 0, 255, 0
]

def starWordPage10 : ByteArray := ByteArray.mk #[
  255, 0, 255, 0, 255, 0, 255, 0, 255, 0, 255, 0, 255, 0, 255, 0, 4, 0, 5, 0, 37, 0, 54, 0, 42, 0, 35, 0, 255, 0, 255, 0,
  255, 0, 255, 0, 255, 0, 255, 0, 255, 0, 255, 0, 255, 0, 255, 0, 255, 0, 255, 0, 36, 0, 5, 0, 7, 0, 38, 0, 53, 0, 54, 0,
  255, 0, 255, 0, 255, 0, 255, 0, 255, 0, 255, 0, 255, 0, 255, 0, 255, 0, 255, 0, 255, 0, 255, 0, 45, 0, 53, 0, 37, 0, 7, 0,
  9, 0, 255, 0, 255, 0, 255, 0, 255, 0, 255, 0, 255, 0, 255, 0, 255, 0, 255, 0, 255, 0, 255, 0, 255, 0, 255, 0, 42, 0, 43, 0
]

def starWordPage11 : ByteArray := ByteArray.mk #[
  40, 0, 33, 0, 34, 0, 35, 0, 255, 0, 255, 0, 255, 0, 255, 0, 255, 0, 255, 0, 255, 0, 255, 0, 255, 0, 255, 0, 255, 0, 255, 0,
  33, 0, 39, 0, 43, 0, 50, 0, 41, 0, 32, 0, 255, 0, 255, 0, 255, 0, 255, 0, 255, 0, 255, 0, 255, 0, 255, 0, 255, 0, 255, 0,
  255, 0, 255, 0, 29, 0, 32, 0, 40, 0, 50, 0, 49, 0, 30, 0, 255, 0, 255, 0, 255, 0, 255, 0, 255, 0, 255, 0, 255, 0, 255, 0,
  255, 0, 255, 0, 255, 0, 255, 0, 54, 0, 55, 0, 43, 0, 39, 0, 35, 0, 36, 0, 255, 0, 255, 0, 255, 0, 255, 0, 255, 0, 255, 0
]

def starWordPage12 : ByteArray := ByteArray.mk #[
  255, 0, 255, 0, 255, 0, 255, 0, 255, 0, 255, 0, 55, 0, 50, 0, 40, 0, 39, 0, 42, 0, 255, 0, 255, 0, 255, 0, 255, 0, 255, 0,
  255, 0, 255, 0, 255, 0, 255, 0, 255, 0, 255, 0, 255, 0, 255, 0, 19, 0, 25, 0, 46, 0, 52, 0, 45, 0, 20, 0, 255, 0, 255, 0,
  255, 0, 255, 0, 255, 0, 255, 0, 255, 0, 255, 0, 255, 0, 255, 0, 255, 0, 255, 0, 44, 0, 52, 0, 53, 0, 38, 0, 9, 0, 20, 0,
  255, 0, 255, 0, 255, 0, 255, 0, 255, 0, 255, 0, 255, 0, 255, 0, 255, 0, 255, 0, 255, 0, 255, 0, 25, 0, 24, 0, 47, 0, 51, 0
]

def starWordPage13 : ByteArray := ByteArray.mk #[
  52, 0, 44, 0, 255, 0, 255, 0, 255, 0, 255, 0, 255, 0, 255, 0, 255, 0, 255, 0, 255, 0, 255, 0, 255, 0, 255, 0, 46, 0, 24, 0,
  23, 0, 28, 0, 48, 0, 51, 0, 255, 0, 255, 0, 255, 0, 255, 0, 255, 0, 255, 0, 255, 0, 255, 0, 255, 0, 255, 0, 255, 0, 255, 0,
  49, 0, 57, 0, 51, 0, 47, 0, 28, 0, 31, 0, 255, 0, 255, 0, 255, 0, 255, 0, 255, 0, 255, 0, 255, 0, 255, 0, 255, 0, 255, 0,
  255, 0, 255, 0, 50, 0, 57, 0, 48, 0, 31, 0, 30, 0, 41, 0, 255, 0, 255, 0, 255, 0, 255, 0, 255, 0, 255, 0, 255, 0, 255, 0
]

def starWordPage14 : ByteArray := ByteArray.mk #[
  255, 0, 255, 0, 255, 0, 255, 0, 40, 0, 43, 0, 55, 0, 57, 0, 49, 0, 41, 0, 255, 0, 255, 0, 255, 0, 255, 0, 255, 0, 255, 0,
  255, 0, 255, 0, 255, 0, 255, 0, 255, 0, 255, 0, 48, 0, 57, 0, 56, 0, 52, 0, 46, 0, 47, 0, 255, 0, 255, 0, 255, 0, 255, 0,
  255, 0, 255, 0, 255, 0, 255, 0, 255, 0, 255, 0, 255, 0, 255, 0, 51, 0, 56, 0, 53, 0, 45, 0, 44, 0, 46, 0, 255, 0, 255, 0,
  255, 0, 255, 0, 255, 0, 255, 0, 255, 0, 255, 0, 255, 0, 255, 0, 255, 0, 255, 0, 38, 0, 45, 0, 52, 0, 56, 0, 54, 0, 37, 0
]

def starWordPage15 : ByteArray := ByteArray.mk #[
  255, 0, 255, 0, 255, 0, 255, 0, 255, 0, 255, 0, 255, 0, 255, 0, 255, 0, 255, 0, 255, 0, 255, 0, 53, 0, 56, 0, 55, 0, 42, 0,
  36, 0, 37, 0, 255, 0, 255, 0, 255, 0, 255, 0, 255, 0, 255, 0, 255, 0, 255, 0, 255, 0, 255, 0, 255, 0, 255, 0, 56, 0, 57, 0,
  50, 0, 43, 0, 42, 0, 54, 0, 255, 0, 255, 0, 255, 0, 255, 0, 255, 0, 255, 0, 255, 0, 255, 0, 255, 0, 255, 0, 255, 0, 255, 0,
  52, 0, 51, 0, 57, 0, 55, 0, 54, 0, 53, 0, 255, 0, 255, 0, 255, 0, 255, 0, 255, 0, 255, 0, 255, 0, 255, 0, 255, 0, 255, 0
]

def starWordPage16 : ByteArray := ByteArray.mk #[
  255, 0, 255, 0, 55, 0, 56, 0, 51, 0, 48, 0, 49, 0, 50, 0, 255, 0, 255, 0, 255, 0, 255, 0, 255, 0, 255, 0, 255, 0, 255, 0,
  255, 0, 255, 0, 255, 0, 255, 0, 59, 0, 76, 0, 75, 0, 2, 0, 1, 0, 255, 0, 255, 0, 255, 0, 255, 0, 255, 0, 255, 0, 255, 0,
  255, 0, 255, 0, 255, 0, 255, 0, 255, 0, 255, 0, 0, 0, 60, 0, 76, 0, 58, 0, 1, 0, 255, 0, 255, 0, 255, 0, 255, 0, 255, 0,
  255, 0, 255, 0, 255, 0, 255, 0, 255, 0, 255, 0, 255, 0, 255, 0, 61, 0, 76, 0, 59, 0, 0, 0, 3, 0, 255, 0, 255, 0, 255, 0
]

def starWordPage17 : ByteArray := ByteArray.mk #[
  255, 0, 255, 0, 255, 0, 255, 0, 255, 0, 255, 0, 255, 0, 255, 0, 255, 0, 255, 0, 62, 0, 76, 0, 60, 0, 3, 0, 34, 0, 255, 0,
  255, 0, 255, 0, 255, 0, 255, 0, 255, 0, 255, 0, 255, 0, 255, 0, 255, 0, 255, 0, 255, 0, 255, 0, 33, 0, 63, 0, 76, 0, 61, 0,
  34, 0, 255, 0, 255, 0, 255, 0, 255, 0, 255, 0, 255, 0, 255, 0, 255, 0, 255, 0, 255, 0, 255, 0, 255, 0, 255, 0, 76, 0, 62, 0,
  33, 0, 32, 0, 64, 0, 255, 0, 255, 0, 255, 0, 255, 0, 255, 0, 255, 0, 255, 0, 255, 0, 255, 0, 255, 0, 255, 0, 255, 0, 255, 0
]

def starWordPage18 : ByteArray := ByteArray.mk #[
  63, 0, 32, 0, 29, 0, 65, 0, 76, 0, 255, 0, 255, 0, 255, 0, 255, 0, 255, 0, 255, 0, 255, 0, 255, 0, 255, 0, 255, 0, 255, 0,
  255, 0, 255, 0, 64, 0, 29, 0, 26, 0, 66, 0, 76, 0, 255, 0, 255, 0, 255, 0, 255, 0, 255, 0, 255, 0, 255, 0, 255, 0, 255, 0,
  255, 0, 255, 0, 255, 0, 255, 0, 65, 0, 26, 0, 21, 0, 67, 0, 76, 0, 255, 0, 255, 0, 255, 0, 255, 0, 255, 0, 255, 0, 255, 0,
  255, 0, 255, 0, 255, 0, 255, 0, 255, 0, 255, 0, 68, 0, 76, 0, 66, 0, 21, 0, 15, 0, 255, 0, 255, 0, 255, 0, 255, 0, 255, 0
]

def starWordPage19 : ByteArray := ByteArray.mk #[
  255, 0, 255, 0, 255, 0, 255, 0, 255, 0, 255, 0, 255, 0, 255, 0, 14, 0, 69, 0, 76, 0, 67, 0, 15, 0, 255, 0, 255, 0, 255, 0,
  255, 0, 255, 0, 255, 0, 255, 0, 255, 0, 255, 0, 255, 0, 255, 0, 255, 0, 255, 0, 76, 0, 68, 0, 14, 0, 13, 0, 70, 0, 255, 0,
  255, 0, 255, 0, 255, 0, 255, 0, 255, 0, 255, 0, 255, 0, 255, 0, 255, 0, 255, 0, 255, 0, 255, 0, 71, 0, 76, 0, 69, 0, 13, 0,
  12, 0, 255, 0, 255, 0, 255, 0, 255, 0, 255, 0, 255, 0, 255, 0, 255, 0, 255, 0, 255, 0, 255, 0, 255, 0, 255, 0, 72, 0, 76, 0
]

def starWordPage20 : ByteArray := ByteArray.mk #[
  70, 0, 12, 0, 11, 0, 255, 0, 255, 0, 255, 0, 255, 0, 255, 0, 255, 0, 255, 0, 255, 0, 255, 0, 255, 0, 255, 0, 255, 0, 255, 0,
  73, 0, 76, 0, 71, 0, 11, 0, 10, 0, 255, 0, 255, 0, 255, 0, 255, 0, 255, 0, 255, 0, 255, 0, 255, 0, 255, 0, 255, 0, 255, 0,
  255, 0, 255, 0, 74, 0, 76, 0, 72, 0, 10, 0, 8, 0, 255, 0, 255, 0, 255, 0, 255, 0, 255, 0, 255, 0, 255, 0, 255, 0, 255, 0,
  255, 0, 255, 0, 255, 0, 255, 0, 75, 0, 76, 0, 73, 0, 8, 0, 6, 0, 255, 0, 255, 0, 255, 0, 255, 0, 255, 0, 255, 0, 255, 0
]

def starWordPage21 : ByteArray := ByteArray.mk #[
  255, 0, 255, 0, 255, 0, 255, 0, 255, 0, 255, 0, 58, 0, 76, 0, 74, 0, 6, 0, 2, 0, 255, 0, 255, 0, 255, 0, 255, 0, 255, 0,
  255, 0, 255, 0, 255, 0, 255, 0, 255, 0, 255, 0, 255, 0, 255, 0, 58, 0, 59, 0, 60, 0, 61, 0, 62, 0, 63, 0, 64, 0, 65, 0,
  66, 0, 67, 0, 68, 0, 69, 0, 70, 0, 71, 0, 72, 0, 73, 0, 74, 0, 75, 0
]

def starWord : Table where
  size := 1386
  pages p := match p with
    | 0 => starWordPage0
    | 1 => starWordPage1
    | 2 => starWordPage2
    | 3 => starWordPage3
    | 4 => starWordPage4
    | 5 => starWordPage5
    | 6 => starWordPage6
    | 7 => starWordPage7
    | 8 => starWordPage8
    | 9 => starWordPage9
    | 10 => starWordPage10
    | 11 => starWordPage11
    | 12 => starWordPage12
    | 13 => starWordPage13
    | 14 => starWordPage14
    | 15 => starWordPage15
    | 16 => starWordPage16
    | 17 => starWordPage17
    | 18 => starWordPage18
    | 19 => starWordPage19
    | 20 => starWordPage20
    | 21 => starWordPage21
    | _ => ByteArray.empty

def capDegreeWordPage0 : ByteArray := ByteArray.mk #[
  5, 0, 6, 0, 6, 0, 6, 0, 6, 0, 6, 0, 6, 0, 6, 0, 6, 0, 6, 0, 6, 0, 6, 0, 6, 0, 6, 0, 5, 0, 6, 0,
  6, 0, 6, 0, 6, 0, 6, 0, 6, 0, 6, 0, 6, 0, 6, 0, 6, 0, 5, 0, 6, 0, 6, 0, 6, 0, 6, 0, 6, 0, 5, 0,
  6, 0, 6, 0, 6, 0, 6, 0, 6, 0, 6, 0, 5, 0, 6, 0, 6, 0, 6, 0, 6, 0, 5, 0, 6, 0, 6, 0, 6, 0, 6, 0,
  6, 0, 6, 0, 6, 0, 6, 0, 6, 0, 6, 0, 6, 0, 6, 0, 6, 0, 6, 0, 4, 0, 4, 0, 4, 0, 4, 0, 4, 0, 4, 0
]

def capDegreeWordPage1 : ByteArray := ByteArray.mk #[
  4, 0, 4, 0, 4, 0, 4, 0, 4, 0, 4, 0, 4, 0, 4, 0, 4, 0, 4, 0, 4, 0, 4, 0
]

def capDegreeWord : Table where
  size := 76
  pages p := match p with
    | 0 => capDegreeWordPage0
    | 1 => capDegreeWordPage1
    | _ => ByteArray.empty

def capStarWordPage0 : ByteArray := ByteArray.mk #[
  3, 0, 60, 0, 59, 0, 1, 0, 4, 0, 255, 0, 2, 0, 5, 0, 4, 0, 0, 0, 59, 0, 58, 0, 1, 0, 58, 0, 75, 0, 6, 0,
  7, 0, 5, 0, 34, 0, 61, 0, 60, 0, 0, 0, 4, 0, 35, 0, 5, 0, 36, 0, 35, 0, 3, 0, 0, 0, 1, 0, 1, 0, 2, 0,
  7, 0, 37, 0, 36, 0, 4, 0, 7, 0, 2, 0, 75, 0, 74, 0, 8, 0, 9, 0, 37, 0, 5, 0, 2, 0, 6, 0, 9, 0, 38, 0,
  6, 0, 74, 0, 73, 0, 10, 0, 20, 0, 9, 0, 8, 0, 20, 0, 45, 0, 38, 0, 7, 0, 6, 0, 20, 0, 8, 0, 73, 0, 72, 0
]

def capStarWordPage1 : ByteArray := ByteArray.mk #[
  11, 0, 19, 0, 10, 0, 72, 0, 71, 0, 12, 0, 18, 0, 19, 0, 11, 0, 71, 0, 70, 0, 13, 0, 17, 0, 18, 0, 70, 0, 69, 0,
  14, 0, 16, 0, 17, 0, 12, 0, 15, 0, 16, 0, 13, 0, 69, 0, 68, 0, 255, 0, 22, 0, 16, 0, 14, 0, 68, 0, 67, 0, 21, 0,
  17, 0, 13, 0, 14, 0, 15, 0, 22, 0, 23, 0, 13, 0, 16, 0, 23, 0, 24, 0, 18, 0, 12, 0, 12, 0, 17, 0, 24, 0, 25, 0,
  19, 0, 11, 0, 18, 0, 25, 0, 44, 0, 20, 0, 10, 0, 11, 0, 9, 0, 8, 0, 10, 0, 19, 0, 44, 0, 45, 0, 67, 0, 66, 0
]

def capStarWordPage2 : ByteArray := ByteArray.mk #[
  26, 0, 27, 0, 22, 0, 15, 0, 28, 0, 23, 0, 16, 0, 15, 0, 21, 0, 27, 0, 16, 0, 22, 0, 28, 0, 47, 0, 24, 0, 17, 0,
  23, 0, 47, 0, 46, 0, 25, 0, 18, 0, 17, 0, 24, 0, 46, 0, 44, 0, 19, 0, 18, 0, 255, 0, 27, 0, 21, 0, 66, 0, 65, 0,
  29, 0, 30, 0, 21, 0, 26, 0, 30, 0, 31, 0, 28, 0, 22, 0, 47, 0, 23, 0, 22, 0, 27, 0, 31, 0, 48, 0, 30, 0, 26, 0,
  65, 0, 64, 0, 32, 0, 41, 0, 26, 0, 29, 0, 41, 0, 49, 0, 31, 0, 27, 0, 48, 0, 28, 0, 27, 0, 30, 0, 49, 0, 255, 0
]

def capStarWordPage3 : ByteArray := ByteArray.mk #[
  41, 0, 29, 0, 64, 0, 63, 0, 33, 0, 40, 0, 32, 0, 63, 0, 62, 0, 34, 0, 39, 0, 40, 0, 39, 0, 33, 0, 62, 0, 61, 0,
  3, 0, 35, 0, 3, 0, 4, 0, 36, 0, 42, 0, 39, 0, 34, 0, 4, 0, 5, 0, 37, 0, 54, 0, 42, 0, 35, 0, 36, 0, 5, 0,
  7, 0, 38, 0, 53, 0, 54, 0, 45, 0, 53, 0, 37, 0, 7, 0, 9, 0, 255, 0, 42, 0, 43, 0, 40, 0, 33, 0, 34, 0, 35, 0,
  33, 0, 39, 0, 43, 0, 50, 0, 41, 0, 32, 0, 29, 0, 32, 0, 40, 0, 50, 0, 49, 0, 30, 0, 54, 0, 55, 0, 43, 0, 39, 0
]

def capStarWordPage4 : ByteArray := ByteArray.mk #[
  35, 0, 36, 0, 55, 0, 50, 0, 40, 0, 39, 0, 42, 0, 255, 0, 19, 0, 25, 0, 46, 0, 52, 0, 45, 0, 20, 0, 44, 0, 52, 0,
  53, 0, 38, 0, 9, 0, 20, 0, 25, 0, 24, 0, 47, 0, 51, 0, 52, 0, 44, 0, 46, 0, 24, 0, 23, 0, 28, 0, 48, 0, 51, 0,
  49, 0, 57, 0, 51, 0, 47, 0, 28, 0, 31, 0, 50, 0, 57, 0, 48, 0, 31, 0, 30, 0, 41, 0, 40, 0, 43, 0, 55, 0, 57, 0,
  49, 0, 41, 0, 48, 0, 57, 0, 56, 0, 52, 0, 46, 0, 47, 0, 51, 0, 56, 0, 53, 0, 45, 0, 44, 0, 46, 0, 38, 0, 45, 0
]

def capStarWordPage5 : ByteArray := ByteArray.mk #[
  52, 0, 56, 0, 54, 0, 37, 0, 53, 0, 56, 0, 55, 0, 42, 0, 36, 0, 37, 0, 56, 0, 57, 0, 50, 0, 43, 0, 42, 0, 54, 0,
  52, 0, 51, 0, 57, 0, 55, 0, 54, 0, 53, 0, 55, 0, 56, 0, 51, 0, 48, 0, 49, 0, 50, 0, 59, 0, 75, 0, 2, 0, 1, 0,
  255, 0, 255, 0, 0, 0, 60, 0, 58, 0, 1, 0, 255, 0, 255, 0, 61, 0, 59, 0, 0, 0, 3, 0, 255, 0, 255, 0, 62, 0, 60, 0,
  3, 0, 34, 0, 255, 0, 255, 0, 33, 0, 63, 0, 61, 0, 34, 0, 255, 0, 255, 0, 62, 0, 33, 0, 32, 0, 64, 0, 255, 0, 255, 0
]

def capStarWordPage6 : ByteArray := ByteArray.mk #[
  63, 0, 32, 0, 29, 0, 65, 0, 255, 0, 255, 0, 64, 0, 29, 0, 26, 0, 66, 0, 255, 0, 255, 0, 65, 0, 26, 0, 21, 0, 67, 0,
  255, 0, 255, 0, 68, 0, 66, 0, 21, 0, 15, 0, 255, 0, 255, 0, 14, 0, 69, 0, 67, 0, 15, 0, 255, 0, 255, 0, 68, 0, 14, 0,
  13, 0, 70, 0, 255, 0, 255, 0, 71, 0, 69, 0, 13, 0, 12, 0, 255, 0, 255, 0, 72, 0, 70, 0, 12, 0, 11, 0, 255, 0, 255, 0,
  73, 0, 71, 0, 11, 0, 10, 0, 255, 0, 255, 0, 74, 0, 72, 0, 10, 0, 8, 0, 255, 0, 255, 0, 75, 0, 73, 0, 8, 0, 6, 0
]

def capStarWordPage7 : ByteArray := ByteArray.mk #[
  255, 0, 255, 0, 58, 0, 74, 0, 6, 0, 2, 0, 255, 0, 255, 0
]

def capStarWord : Table where
  size := 456
  pages p := match p with
    | 0 => capStarWordPage0
    | 1 => capStarWordPage1
    | 2 => capStarWordPage2
    | 3 => capStarWordPage3
    | 4 => capStarWordPage4
    | 5 => capStarWordPage5
    | 6 => capStarWordPage6
    | 7 => capStarWordPage7
    | _ => ByteArray.empty

def star (v : Fin 77) : List (Fin 77) :=
  (List.range (degreeWord.read v.val)).map fun i =>
    Fin.ofNat 77 (starWord.read (18*v.val+i))

theorem row_nodup : ∀ v, (star v).Nodup := by
  apply StoppedCapDuals.allChecked_sound
  decide +kernel
theorem row_local : ∀ v, (star v).all (fun w => decide
    (v ∈ star w ∧ w ≠ v)) = true := by
  apply StoppedCapDuals.allChecked_sound
  decide +kernel

def ambient : SimpleGraph (Fin 77) where
  Adj u v := v ∈ star u
  symm := ⟨fun _ _ h => (of_decide_eq_true (List.all_eq_true.mp (row_local _) _ h)).1⟩
  loopless := ⟨fun v h => (of_decide_eq_true (List.all_eq_true.mp (row_local v) v h)).2 rfl⟩
instance : DecidableRel ambient.Adj := by unfold ambient; infer_instance

def rows : GraphRotationRows.Rows ambient := ⟨star,row_nodup,fun _ _ => Iff.rfl⟩
def rotation := rows.rotation (⟨(76,58),by decide +kernel⟩ : ambient.Dart)
theorem cyclic : rotation.IsVertexwiseCyclic := rows.cyclic _
def faceStep (p : Fin 77 × Fin 77) := (p.2,rows.next p.2 p.1)
theorem faces_checked : ∀ u, (star u).all (fun v => decide
    (faceStep (faceStep (faceStep (u,v))) = (u,v))) = true := by
  apply StoppedCapDuals.allChecked_sound
  decide +kernel
theorem triangular : ExceptionalOverlap.Triangular rotation := by
  intro d
  apply Dart.ext
  change faceStep (faceStep (faceStep d.toProd)) = d.toProd
  exact of_decide_eq_true (List.all_eq_true.mp (faces_checked d.fst) d.snd d.adj)

def tour : List (Fin 77) := [76,58,2,1,5,7,37,36,4,35,3,0,60,59,60,61,34,39,33,32,29,26,21,15,16,17,12,11,10,8,6,75,74,73,72,71,70,13,69,14,68,67,66,65,64,63,62,63,64,65,66,67,68,14,69,13,70,71,72,73,74,75,6,9,20,19,18,24,23,22,28,27,30,41,40,43,42,54,55,50,49,48,47,46,44,25,44,52,45,53,38,53,56,51,57,51,56,53,45,52,44,46,47,48,31,48,49,50,55,54,42,43,40,41,30,27,28,22,23,24,18,19,20,9,6,8,10,11,12,17,16,15,21,26,29,32,33,39,34,61,60,0,3,35,4,36,37,7,5,1,2,58,76]
theorem tour_chain : tour.IsChain ambient.Adj := by decide +kernel
theorem tour_covers : ∀ v : Fin 77, v ∈ tour := by
  apply StoppedCapDuals.allChecked_sound
  decide +kernel
theorem connected : ambient.Connected := by
  let p := Walk.ofSupport tour (by decide +kernel) tour_chain
  have reach (v : Fin 77) : ambient.Reachable (tour.head (by decide +kernel)) v := by
    refine ⟨p.takeUntil v ?_⟩
    simpa only [p,Walk.support_ofSupport] using tour_covers v
  exact ⟨fun u v => (reach u).symm.trans (reach v)⟩
theorem dart_count : Nat.card ambient.Dart = 450 := by
  rw [rows.dart_count]
  decide +kernel
theorem planar : (SimpleGraphBridge.rotationHypermap rotation).Planar :=
  (GraphTriangulationEuler.planar_iff_balance rotation cyclic connected
    (GraphTriangulationEuler.covered connected) triangular).mpr
      (by rw [Nat.card_fin,dart_count])

def capStar (v : Fin 76) : List (Fin 76) :=
  (List.range (capDegreeWord.read v.val)).map fun i =>
    Fin.ofNat 76 (capStarWord.read (6*v.val+i))
theorem cap_local : ∀ v, (capStar v).all (fun w => decide
    (v ∈ capStar w ∧ w ≠ v)) = true := by
  apply StoppedCapDuals.allChecked_sound
  decide +kernel
def cap : SimpleGraph (Fin 76) where
  Adj u v := v ∈ capStar u
  symm := ⟨fun _ _ h => (of_decide_eq_true (List.all_eq_true.mp (cap_local _) _ h)).1⟩
  loopless := ⟨fun v h => (of_decide_eq_true (List.all_eq_true.mp (cap_local v) v h)).2 rfl⟩
instance : DecidableRel cap.Adj := by unfold cap; infer_instance

theorem old_upper_checked : ∀ p : Fin 58 × Fin 3,
    StoppedCapDuals.upper 1 p.1 p.2 < 58 →
      cap.Adj (p.1.castLE (by decide))
        (Fin.ofNat 76 (StoppedCapDuals.upper 1 p.1 p.2)) := by
  apply StoppedCapDuals.allChecked_sound
  decide +kernel
theorem old_rows_checked : ∀ u : Fin 58,
    (capStar (u.castLE (by decide))).all (fun w => decide
      (w.val < 58 → (StoppedCapDuals.graph 1).Adj u (Fin.ofNat 58 w.val))) = true := by
  apply StoppedCapDuals.allChecked_sound
  decide +kernel

/-- Sparse edge checks prove the exact old induced graph, avoiding a
quadratic adjacency decision while retaining both directions. -/
theorem old_edges (u v : Fin 58) :
    (StoppedCapDuals.graph 1).Adj u v ↔
      cap.Adj (u.castLE (by decide)) (v.castLE (by decide)) := by
  constructor
  · intro edge
    obtain ⟨j,hj⟩ := edge.2
    rcases hj with hj | hj
    · have read := old_upper_checked (u,j) (by rw [hj]; exact v.isLt)
      have equal : Fin.ofNat 76 (StoppedCapDuals.upper 1 u j) = v.castLE (by decide) := by
        apply Fin.ext
        change StoppedCapDuals.upper 1 u j % 76 = v.val
        rw [hj,Nat.mod_eq_of_lt (Nat.lt_trans v.isLt (by decide : 58 < 76))]
      rwa [equal] at read
    · have read := old_upper_checked (v,j) (by rw [hj]; exact u.isLt)
      have equal : Fin.ofNat 76 (StoppedCapDuals.upper 1 v j) = u.castLE (by decide) := by
        apply Fin.ext
        change StoppedCapDuals.upper 1 v j % 76 = u.val
        rw [hj,Nat.mod_eq_of_lt (Nat.lt_trans u.isLt (by decide : 58 < 76))]
      rw [equal] at read
      exact read.symm
  · intro edge
    have read := of_decide_eq_true
      (List.all_eq_true.mp (old_rows_checked u) (v.castLE (by decide)) edge)
    have equal : Fin.ofNat 58 ((v.castLE (by decide : 58 ≤ 76)).val) = v := by
      apply Fin.ext
      exact Nat.mod_eq_of_lt v.isLt
    simpa only [equal] using read v.isLt

theorem read_edges : ∀ u, (capStar u).all (fun v => decide
    (ambient.Adj u.castSucc v.castSucc)) = true := by
  apply StoppedCapDuals.allChecked_sound
  decide +kernel
def read : cap →g ambient where
  toFun := Fin.castSucc
  map_rel' := fun h => of_decide_eq_true (List.all_eq_true.mp (read_edges _) _ h)
def port (i : Fin 4) : Fin 76 := Fin.ofNat 76 (58+i.val)
theorem turns : ∀ i j : Fin 4, i.val+1 = j.val →
    faceStep ((port i).castSucc,76) = (76,(port j).castSucc) := by decide +kernel

end FourColor.GrownCapGeometry
