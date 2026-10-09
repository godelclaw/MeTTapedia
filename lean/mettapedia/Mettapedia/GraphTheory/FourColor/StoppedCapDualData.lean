import Mettapedia.GraphTheory.Kempe.OrderedElimination
import Mettapedia.GraphTheory.FourColor.StoppedRowResidualGeometry

/-! # Actual face graphs of the two exposed stopping caps

Compact geometry charts retain every original source incidence and its
smaller-map face correspondence. Each cap has a complete low-degree
elimination order, so all its proper four-colourings are Kempe connected.
Transport into physical edge repairs and universal ring reconstruction
remain separate obligations.
-/

namespace Mettapedia.GraphTheory.FourColor.StoppedCapDuals

open Mettapedia.GraphTheory.Kempe.OrderedElimination
open CubicRotationByteCertificate GoertzelV24FaceOrbitIncidence
open StoppedRowResidualGeometry StoppedRowCommandConsumers.Residual228

set_option maxRecDepth 100000
set_option maxHeartbeats 20000000

def sideWord : ByteArray := ByteArray.mk #[
  0, 0, 0, 1, 1, 1, 2, 2, 2, 2, 2, 2, 0, 2, 0, 2, 0, 0, 2, 0, 0, 2, 2, 1, 1, 1, 1, 1, 1, 0, 1, 1,
  0, 0, 1, 1, 1, 1, 1, 1, 0, 0, 0, 2, 2, 2, 1, 0, 0, 0, 1, 1, 2, 2, 2, 2, 2, 2, 0, 2, 2, 0, 0, 2,
  2, 2, 2, 2, 2, 0, 0, 0, 1, 1, 1, 2, 0, 0, 0, 2, 2, 1, 1, 1, 1, 1, 1, 0, 1, 1, 0, 0, 1, 1, 1, 1,
  1, 1, 0, 0, 0, 2, 2, 2, 0, 1, 0, 0, 1, 1, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
  1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
  1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2,
  2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2,
  2, 2, 2, 2
]

def faceWord : ByteArray := ByteArray.mk #[
  23, 16, 4, 0, 3, 14, 24, 20, 19, 5, 6, 27, 26, 21, 22, 93, 34, 28, 29, 36, 37, 88, 44, 49, 50, 54, 61, 62, 58, 57, 51, 52,
  86, 65, 72, 64, 59, 60, 84, 66, 67, 73, 76, 79, 77, 78, 80, 81, 82, 85, 87, 83, 94, 91, 90, 89, 92, 95, 12, 1, 2, 13, 8, 7,
  15, 9, 17, 18, 25, 30, 31, 35, 42, 43, 39, 38, 32, 33, 96, 46, 45, 40, 41, 99, 53, 47, 48, 55, 56, 104, 63, 68, 69, 74, 10, 11,
  113, 70, 71, 106, 75, 108, 97, 98, 100, 101, 102, 105, 107, 103, 114, 111, 110, 109, 112, 115
]

def upperWord : ByteArray := ByteArray.mk #[
  1, 6, 7, 2, 7, 8, 3, 8, 9, 4, 9, 10, 5, 10, 42, 34, 41, 42, 7, 11, 12, 8, 12, 13, 9, 13, 14, 10, 14, 15, 15, 42,
  45, 12, 16, 17, 13, 17, 18, 14, 18, 54, 15, 53, 54, 45, 53, 255, 17, 19, 20, 18, 20, 21, 21, 54, 55, 20, 22, 32, 21, 32, 50, 50,
  55, 255, 23, 31, 32, 24, 30, 31, 25, 29, 30, 26, 28, 29, 27, 28, 255, 28, 33, 35, 29, 35, 36, 30, 36, 37, 31, 37, 38, 32, 38, 49,
  49, 50, 255, 34, 35, 39, 39, 41, 255, 36, 39, 40, 37, 40, 47, 38, 47, 48, 48, 49, 255, 40, 41, 43, 43, 46, 47, 42, 43, 44, 44, 45,
  255, 44, 46, 255, 45, 46, 52, 52, 53, 255, 47, 51, 52, 48, 51, 255, 49, 51, 57, 50, 57, 255, 55, 57, 255, 52, 56, 57, 53, 56, 255, 54,
  56, 255, 55, 56, 255, 56, 57, 255, 57, 255, 255, 255, 255, 255, 1, 3, 4, 2, 4, 5, 5, 6, 7, 4, 34, 35, 5, 35, 36, 7, 36, 37,
  7, 8, 9, 9, 37, 38, 9, 10, 20, 20, 38, 45, 11, 19, 20, 12, 18, 19, 13, 17, 18, 14, 16, 17, 15, 16, 255, 16, 21, 22, 17, 22,
  23, 18, 23, 24, 19, 24, 25, 20, 25, 44, 44, 45, 255, 22, 26, 27, 23, 27, 28, 24, 28, 47, 25, 46, 47, 44, 46, 255, 27, 29, 30, 28,
  30, 31, 31, 47, 48, 30, 32, 41, 31, 41, 49, 48, 49, 255, 33, 40, 41, 34, 39, 40, 35, 39, 255, 36, 39, 42, 37, 42, 54, 38, 53, 54,
  45, 53, 255, 40, 42, 43, 41, 43, 50, 49, 50, 255, 43, 54, 55, 50, 55, 255, 45, 46, 52, 52, 53, 255, 47, 51, 52, 48, 51, 255, 49, 51,
  57, 50, 57, 255, 55, 57, 255, 52, 56, 57, 53, 56, 255, 54, 56, 255, 55, 56, 255, 56, 57, 255, 57, 255, 255, 255, 255, 255
]

def inverseWord : ByteArray := ByteArray.mk #[
  3, 255, 255, 4, 2, 9, 10, 255, 255, 255, 255, 255, 255, 255, 5, 255, 1, 255, 255, 8, 7, 13, 14, 0, 6, 255, 12, 11, 17, 18, 255, 255,
  255, 255, 16, 255, 19, 20, 255, 255, 255, 255, 255, 255, 22, 255, 255, 255, 255, 23, 24, 30, 31, 255, 25, 255, 255, 29, 28, 36, 37, 26, 27, 255,
  35, 33, 39, 40, 255, 255, 255, 255, 34, 41, 255, 255, 42, 44, 45, 43, 46, 47, 48, 51, 38, 49, 32, 50, 21, 55, 54, 53, 56, 15, 52, 57,
  255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 1, 2, 255, 255, 255, 255, 5, 4, 7, 36, 37,
  0, 3, 255, 6, 255, 8, 9, 255, 255, 255, 255, 255, 255, 10, 255, 255, 255, 255, 11, 12, 18, 19, 255, 13, 255, 255, 17, 16, 23, 24, 14, 15,
  255, 22, 21, 27, 28, 255, 255, 255, 255, 26, 255, 29, 30, 255, 255, 255, 255, 255, 255, 32, 255, 255, 255, 255, 33, 34, 39, 40, 255, 255, 35, 42,
  255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 20, 44, 45, 25, 46, 47, 48, 51, 31, 49, 41, 50,
  43, 55, 54, 53, 56, 38, 52, 57
]

def mappedFaceWord : ByteArray := ByteArray.mk #[
  11, 5, 1, 0, 3, 51, 12, 15, 14, 2, 4, 19, 18, 16, 17, 75, 23, 20, 21, 22, 26, 70, 28, 32, 33, 35, 40, 42, 44, 43, 38, 39,
  68, 48, 52, 47, 45, 46, 66, 49, 50, 55, 58, 61, 59, 60, 62, 63, 64, 67, 69, 65, 76, 73, 72, 71, 74, 77, 0, 1, 5, 3, 7, 6,
  11, 8, 12, 13, 19, 23, 22, 28, 32, 33, 29, 27, 24, 25, 78, 35, 34, 30, 31, 81, 40, 36, 37, 42, 41, 86, 48, 52, 51, 56, 9, 10,
  95, 53, 54, 88, 57, 90, 79, 80, 82, 83, 84, 87, 89, 85, 96, 93, 92, 91, 94, 97
]

def witnessTablePage0 : ByteArray := ByteArray.mk #[
  91, 0, 94, 0, 92, 0, 72, 0, 76, 0, 73, 0, 9, 0, 70, 0, 10, 0, 12, 0, 11, 0, 13, 0, 95, 1, 14, 0, 94, 1, 68, 1,
  69, 1, 97, 1, 95, 0, 109, 0, 106, 0, 77, 0, 103, 0, 79, 0, 71, 0, 80, 0, 83, 0, 16, 0, 86, 0, 210, 1, 211, 1, 93, 1,
  105, 1, 110, 0, 139, 0, 112, 0, 104, 0, 113, 0, 116, 0, 82, 0, 119, 0, 192, 1, 213, 1, 202, 1, 193, 1, 217, 1, 219, 1, 255, 255,
  140, 0, 150, 0, 152, 0, 115, 0, 155, 0, 177, 1, 178, 1, 195, 1, 187, 1, 151, 0, 161, 1, 159, 1, 180, 1, 160, 1, 172, 1, 183, 1
]

def witnessTablePage1 : ByteArray := ByteArray.mk #[
  186, 1, 255, 255, 222, 0, 224, 0, 162, 1, 216, 0, 218, 0, 221, 0, 246, 0, 244, 0, 217, 0, 9, 1, 250, 0, 247, 0, 12, 1, 10, 1,
  255, 255, 13, 1, 27, 1, 24, 1, 251, 0, 21, 1, 253, 0, 245, 0, 254, 0, 1, 1, 220, 0, 4, 1, 144, 1, 165, 1, 145, 1, 154, 1,
  168, 1, 171, 1, 255, 255, 60, 1, 28, 1, 30, 1, 61, 1, 70, 1, 255, 255, 22, 1, 31, 1, 34, 1, 0, 1, 37, 1, 126, 1, 147, 1,
  127, 1, 136, 1, 150, 1, 153, 1, 255, 255, 33, 1, 73, 1, 111, 1, 112, 1, 121, 1, 129, 1, 100, 1, 114, 1, 103, 1, 102, 1, 106, 1
]

def witnessTablePage2 : ByteArray := ByteArray.mk #[
  255, 255, 117, 1, 120, 1, 255, 255, 109, 1, 123, 1, 226, 1, 225, 1, 223, 1, 255, 255, 132, 1, 138, 1, 229, 1, 135, 1, 139, 1, 255, 255,
  156, 1, 142, 1, 244, 1, 174, 1, 247, 1, 255, 255, 189, 1, 250, 1, 255, 255, 232, 1, 241, 1, 243, 1, 235, 1, 234, 1, 255, 255, 201, 1,
  205, 1, 255, 255, 198, 1, 204, 1, 255, 255, 207, 1, 253, 1, 255, 255, 0, 2, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 40, 0, 46, 0,
  41, 0, 18, 0, 22, 0, 19, 0, 20, 0, 56, 0, 26, 0, 47, 0, 83, 1, 78, 1, 23, 0, 75, 1, 28, 0, 25, 0, 29, 0, 32, 0
]

def witnessTablePage3 : ByteArray := ByteArray.mk #[
  55, 0, 63, 0, 64, 0, 67, 0, 35, 0, 123, 2, 65, 0, 7, 2, 6, 2, 5, 2, 126, 2, 17, 2, 132, 0, 133, 0, 9, 2, 129, 0,
  130, 0, 134, 0, 159, 0, 158, 0, 131, 0, 179, 0, 164, 0, 161, 0, 182, 0, 178, 0, 255, 255, 181, 0, 197, 0, 194, 0, 163, 0, 191, 0,
  167, 0, 157, 0, 166, 0, 170, 0, 137, 0, 169, 0, 24, 2, 12, 2, 23, 2, 15, 2, 14, 2, 18, 2, 255, 255, 196, 0, 227, 0, 200, 0,
  190, 0, 199, 0, 203, 0, 173, 0, 202, 0, 39, 2, 27, 2, 33, 2, 38, 2, 29, 2, 32, 2, 255, 255, 226, 0, 240, 0, 239, 0, 206, 0
]

def witnessTablePage4 : ByteArray := ByteArray.mk #[
  238, 0, 57, 2, 56, 2, 42, 2, 48, 2, 242, 0, 73, 2, 72, 2, 60, 2, 71, 2, 66, 2, 62, 2, 65, 2, 255, 255, 50, 1, 51, 1,
  75, 2, 47, 1, 48, 1, 52, 1, 82, 1, 49, 1, 255, 255, 76, 1, 81, 1, 88, 1, 31, 0, 91, 1, 104, 2, 122, 2, 114, 2, 105, 2,
  129, 2, 131, 2, 255, 255, 55, 1, 87, 1, 90, 2, 78, 2, 89, 2, 84, 2, 80, 2, 83, 2, 255, 255, 93, 2, 107, 2, 99, 2, 95, 2,
  98, 2, 255, 255, 21, 2, 35, 2, 138, 2, 137, 2, 135, 2, 255, 255, 44, 2, 50, 2, 141, 2, 47, 2, 51, 2, 255, 255, 68, 2, 54, 2
]

def witnessTablePage5 : ByteArray := ByteArray.mk #[
  156, 2, 86, 2, 159, 2, 255, 255, 101, 2, 162, 2, 255, 255, 144, 2, 153, 2, 155, 2, 147, 2, 146, 2, 255, 255, 113, 2, 117, 2, 255, 255,
  110, 2, 116, 2, 255, 255, 119, 2, 165, 2, 255, 255, 168, 2, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255
]

def witnessTable : Table where
  size := 348
  pages p := match p with
    | 0 => witnessTablePage0
    | 1 => witnessTablePage1
    | 2 => witnessTablePage2
    | 3 => witnessTablePage3
    | 4 => witnessTablePage4
    | 5 => witnessTablePage5
    | _ => ByteArray.empty


/-- Boolean folding avoids constructing a large nested universal decider.
The interpretation below remains a kernel proof of each stated predicate. -/
class Enumeration (A : Type) where
  values : List A
  complete : ∀ a, a ∈ values

instance (n : Nat) : Enumeration (Fin n) :=
  ⟨List.finRange n, by simp⟩

instance {A B : Type} [Enumeration A] [Enumeration B] : Enumeration (A × B) :=
  ⟨Enumeration.values.product Enumeration.values, fun a =>
    List.mem_product.mpr ⟨Enumeration.complete a.1, Enumeration.complete a.2⟩⟩

def allChecked {A : Type} [Enumeration A] (p : A → Prop) [DecidablePred p] : Bool :=
  Enumeration.values.all (fun a => decide (p a))

theorem allChecked_sound {A : Type} [Enumeration A] (p : A → Prop) [DecidablePred p]
    (h : allChecked p = true) : ∀ a, p a := by
  intro a
  exact of_decide_eq_true ((List.all_eq_true.mp h) a (Enumeration.complete a))

def inside (s : Fin 2) (v : Fin 228) : Prop :=
  (sideWord.get! v.val).toNat = s.val + 1

instance (s : Fin 2) : DecidablePred (inside s) := fun v =>
  inferInstanceAs (Decidable ((sideWord.get! v.val).toNat = s.val + 1))

def face (s : Fin 2) (v : Fin 58) : Fin 116 :=
  Fin.ofNat 116 ((faceWord.get! (58*s.val + v.val)).toNat)

def indexOf (s : Fin 2) (f : Fin 116) : Nat :=
  (inverseWord.get! (116*s.val + f.val)).toNat

def localFace (s : Fin 2) (f : Fin 116) : Fin 58 := Fin.ofNat 58 (indexOf s f)

def upper (s : Fin 2) (v : Fin 58) (j : Fin 3) : Nat :=
  (upperWord.get! (174*s.val + 3*v.val + j.val)).toNat

def graph (s : Fin 2) : SimpleGraph (Fin 58) := forwardGraph (upper s)

instance (s : Fin 2) : DecidableRel (graph s).Adj := inferInstanceAs
  (DecidableRel (forwardGraph (upper s)).Adj)

def witness (s : Fin 2) (v : Fin 58) (j : Fin 3) : Source.RS.D :=
  position 228 (witnessTable.read (174*s.val + 3*v.val + j.val))

def mappedFace (s : Fin 2) (v : Fin 58) : Fin 98 :=
  Fin.ofNat 98 ((mappedFaceWord.get! (58*s.val + v.val)).toNat)

def smallerDart (d : Source.RS.D) : Smaller.RS.D :=
  (Fin.ofNat 192 (chart.read d.1.val), d.2)

theorem partition_checked : ∀ v : Fin 228,
    keep v ↔ inside 0 v ∨ inside 1 v := by
  exact allChecked_sound _ (by decide +kernel)

theorem intact_side_checked : ∀ s : Fin 2, ∀ d : Source.RS.D,
    inside s d.1 → keep (Source.RS.alpha d).1 → inside s (Source.RS.alpha d).1 := by
  have h := allChecked_sound
    (fun x : Fin 2 × Source.RS.D => inside x.1 x.2.1 →
      keep (Source.RS.alpha x.2).1 → inside x.1 (Source.RS.alpha x.2).1)
    (by decide +kernel)
  exact fun s d => h (s, d)

theorem higher_checked : ∀ s v j, upper s v j < 58 → v.val < upper s v j := by
  have h := allChecked_sound
    (fun x : Fin 2 × (Fin 58 × Fin 3) => upper x.1 x.2.1 x.2.2 < 58 →
      x.2.1.val < upper x.1 x.2.1 x.2.2) (by decide +kernel)
  exact fun s v j => h (s, (v, j))

theorem face_index_checked :
    (∀ s v, localFace s (face s v) = v) ∧
    (∀ s f, indexOf s f < 58 → face s (localFace s f) = f) := by
  have h1 := allChecked_sound
    (fun x : Fin 2 × Fin 58 => localFace x.1 (face x.1 x.2) = x.2) (by decide +kernel)
  have h2 := allChecked_sound
    (fun x : Fin 2 × Fin 116 => indexOf x.1 x.2 < 58 →
      face x.1 (localFace x.1 x.2) = x.2) (by decide +kernel)
  exact ⟨fun s v => h1 (s, v), fun s f => h2 (s, f)⟩

theorem edges_checked : ∀ s : Fin 2, ∀ d : Source.RS.D, inside s d.1 →
    indexOf s (Source.faceLabel d) < 58 ∧
    indexOf s (Source.faceLabel (Source.RS.alpha d)) < 58 ∧
    (graph s).Adj (localFace s (Source.faceLabel d))
      (localFace s (Source.faceLabel (Source.RS.alpha d))) := by
  have h := allChecked_sound
    (fun x : Fin 2 × Source.RS.D => inside x.1 x.2.1 →
      indexOf x.1 (Source.faceLabel x.2) < 58 ∧
      indexOf x.1 (Source.faceLabel (Source.RS.alpha x.2)) < 58 ∧
      (graph x.1).Adj (localFace x.1 (Source.faceLabel x.2))
        (localFace x.1 (Source.faceLabel (Source.RS.alpha x.2)))) (by decide +kernel)
  exact fun s d => h (s, d)

theorem witnesses_checked : ∀ s v j, upper s v j < 58 →
    inside s (witness s v j).1 ∧
    ((Source.faceLabel (witness s v j) = face s v ∧
      Source.faceLabel (Source.RS.alpha (witness s v j)) =
        face s (Fin.ofNat 58 (upper s v j))) ∨
     (Source.faceLabel (witness s v j) = face s (Fin.ofNat 58 (upper s v j)) ∧
      Source.faceLabel (Source.RS.alpha (witness s v j)) = face s v)) := by
  have h := allChecked_sound
    (fun x : Fin 2 × (Fin 58 × Fin 3) =>
      let s := x.1; let v := x.2.1; let j := x.2.2
      upper s v j < 58 → inside s (witness s v j).1 ∧
        ((Source.faceLabel (witness s v j) = face s v ∧
          Source.faceLabel (Source.RS.alpha (witness s v j)) =
            face s (Fin.ofNat 58 (upper s v j))) ∨
         (Source.faceLabel (witness s v j) = face s (Fin.ofNat 58 (upper s v j)) ∧
          Source.faceLabel (Source.RS.alpha (witness s v j)) = face s v))) (by decide +kernel)
  exact fun s v j => h (s, (v, j))

theorem mapped_faces_checked : ∀ s : Fin 2, ∀ d : Source.RS.D, inside s d.1 →
    mappedFace s (localFace s (Source.faceLabel d)) = Smaller.faceLabel (smallerDart d) ∧
    mappedFace s (localFace s (Source.faceLabel (Source.RS.alpha d))) =
      Smaller.faceLabel (Smaller.RS.alpha (smallerDart d)) := by
  have h := allChecked_sound
    (fun x : Fin 2 × Source.RS.D => inside x.1 x.2.1 →
      mappedFace x.1 (localFace x.1 (Source.faceLabel x.2)) =
        Smaller.faceLabel (smallerDart x.2) ∧
      mappedFace x.1 (localFace x.1 (Source.faceLabel (Source.RS.alpha x.2))) =
        Smaller.faceLabel (Smaller.RS.alpha (smallerDart x.2))) (by decide +kernel)
  exact fun s d => h (s, d)


end Mettapedia.GraphTheory.FourColor.StoppedCapDuals
