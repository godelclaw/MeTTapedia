import MettapediaFourColor.TriangularRefinementLabels
import MettapediaFourColor.CubicDualGeometry
import Mettapedia.GraphTheory.FourColor.RefinedIcosahedralSourceGeometry

/-!
# Native vertex readings on refined icosahedral spheres

The twenty triangular cells use twelve actual coarse labels. Edge mates
reverse their endpoint labels. All refinement frequencies therefore carry
a native spherical triangulation and seam-consistent barycentric readings.
-/

namespace FourColor.RefinedIcosahedralLabels

open Mettapedia.GraphTheory.FourColor
open RefinedIcosahedralBelt GoertzelV24FaceOrbitIncidence
open TriangularRefinementCoordinates EulerianSphere
open GoertzelV24BridgelessFaceTwoSided

noncomputable section
set_option backward.isDefEq.respectTransparency false

def top (i : Fin 5) : Fin 12 := ⟨2+i.val,by omega⟩
def bottom (i : Fin 5) : Fin 12 := ⟨7+i.val,by omega⟩

/-- Cyclically ordered corners of the actual original cells. -/
def vertex (q : CoarseVertex × Fin 3) : Fin 12 :=
  let i := q.1.1
  match q.1.2.val,q.2.val with
  | 0,0 => 0 | 0,1 => top i | 0,_ => top (i+1)
  | 1,0 => top i | 1,1 => bottom i | 1,_ => top (i+1)
  | 2,0 => top (i+1) | 2,1 => bottom i | 2,_ => bottom (i+1)
  | _,0 => 1 | _,1 => bottom (i+1) | _,_ => bottom i

def labels : Labels (V := Fin 12) coarse where
  vertex := vertex
  mate_start := by decide +kernel

theorem corners_distinct : ∀ c : CoarseVertex, Function.Injective (fun s => vertex (c,s)) := by
  decide +kernel

variable (k : ℕ) [NeZero k]

theorem two : GoertzelV24OrbitFaceTwoSided.OrbitFacesTwoSided (map k) := GoertzelV24BridgelessFaceTwoSided.BridgelessSphericalCubicMapData.orbitFacesTwoSided
  (map k) (RefinedIcosahedralSourceGeometry.source_class (k := k))

abbrev rotation := CubicDualGeometry.dual (map k) (two k)

theorem geometry : Geometry (rotation k) :=
  CubicDualGeometry.geometry (map k) (two k) RefinedIcosahedralSourceGeometry.source_class

theorem degree_dart (d : FineDart k) :
    degree (rotation k) (dartOrbitFace (map k) d) = ((map k).faceOrbit d).card :=
  CubicDualGeometry.degree_dart (map k) (two k) d

theorem minimum_five (v : OrbitFace (map k)) : 5 ≤ degree (rotation k) v := by
  obtain ⟨d,rfl⟩ := exists_dartOrbitFace_eq (map k) v
  rw [degree_dart]
  rcases TriangularRefinementFaceLengths.short_faces_of_coarse (k := k) coarse
    (fun q => Or.inl (RefinedIcosahedralFaceSupply.coarse_face_five q)) d with five | six
  · change ((map k).faceOrbit d).card = 5 at five
    omega
  · change ((map k).faceOrbit d).card = 6 at six
    omega

/-- Inverted elementary triangles provide degree-six sites directly from
computed facial orbits. Boundary injectivity remains a separate obligation. -/
theorem down_degree (c : CoarseVertex) (i j : ℕ) (h : i+j+1 < k) (s : Fin 3) :
    degree (rotation k)
      (dartOrbitFace (map k) (c,(TriangularCellSubdivision.down k i j h,s))) = 6 := by
  rw [degree_dart]
  exact TriangularRefinementFaceLengths.down_six coarse c i j h s

end
end FourColor.RefinedIcosahedralLabels
