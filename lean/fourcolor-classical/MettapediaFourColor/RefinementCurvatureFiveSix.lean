import Mettapedia.GraphTheory.FourColor.TriangularRefinementCurvature

/-!
# Curvature preservation with mixed degree-five/six coarse vertices

Only original degree-five corners contribute odd curvature. Every new
vertex has degree six, so the original twelve defects and Euler identity
are retained under arbitrary positive refinement frequencies.
-/

namespace FourColor.RefinementCurvatureFiveSix

open Mettapedia.GraphTheory.FourColor
open TriangularRefinement TriangularCellSubdivision TriangularRefinementFaces
open TriangularRefinementFaceLengths TriangularRefinementCurvature
open GoertzelV24FaceOrbitIncidence

noncomputable section
set_option backward.isDefEq.respectTransparency false
variable {C : Type} [Fintype C] [DecidableEq C]
variable (A : Coarse C) {k : ℕ} [NeZero k]

theorem five_iff_coarse_corner
    (d : TriangularRefinement.Dart C k) :
    ((map (k := k) A).faceOrbit d).card = 5 ↔ ∃ q, (coarseFace A q).card = 5 ∧ corner q = d := by
  constructor
  · rcases d with ⟨c, ⟨⟨⟨b, i, j⟩, bound⟩, s⟩⟩
    cases b
    · have h : i.val + j.val < k := by simpa using bound
      change ((map (k := k) A).faceOrbit (c, (up k i.val j.val h, s))).card = 5 → _
      intro five
      by_cases hb : Boundary (up k i.val j.val h, s)
      · let t := segment (up k i.val j.val h, s)
        have eq : boundaryDart s t = (up k i.val j.val h, s) :=
          boundaryDart_segment _ hb
        by_cases hz : t.val = 0
        · have zero : t = 0 := Fin.ext (by simpa using hz)
          have actual : corner (k := k) (c, s) = (c, (up k i.val j.val h, s)) := by
            change (c, boundaryDart s 0) = _
            rw [← zero, eq]
          refine ⟨(c, s), ?_, actual⟩
          rw [← corner_card (k := k) A, actual]
          exact five
        · have six := boundary_six A c s t (by omega)
          rw [eq, five] at six
          omega
      · have six := up_interior_six A c i.val j.val h s hb
        omega
    · have h : i.val + j.val + 1 < k := by simpa using bound
      change ((map (k := k) A).faceOrbit (c, (down k i.val j.val h, s))).card = 5 → _
      intro five
      have six := down_six A c i.val j.val h s
      omega
  · rintro ⟨q, five, rfl⟩
    rw [corner_card]
    exact five

def coarseFiveDarts : Finset (C × Fin 3) :=
  Finset.univ.filter fun q => (coarseFace A q).card = 5

theorem fiveDarts_image : fiveDarts (k := k) A =
    (coarseFiveDarts A).image (corner (C := C) (k := k)) := by
  classical
  ext d
  simp only [fiveDarts, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.mem_image, coarseFiveDarts]
  exact five_iff_coarse_corner A d

theorem fiveDarts_card_preserved :
    (fiveDarts (k := k) A).card = (coarseFiveDarts A).card := by
  classical
  rw [fiveDarts_image, Finset.card_image_of_injective _ (corner_injective (k := k))]

theorem twelve_pentagons (count : (coarseFiveDarts A).card = 60) :
    (pentagons (k := k) A).card = 12 := by
  have h := fiveDarts_card_preserved (k := k) A
  rw [pentagons_fibre_count, count] at h
  omega

theorem euler (short : ∀ q, (coarseFace A q).card = 5 ∨ (coarseFace A q).card = 6)
    (count : (coarseFiveDarts A).card = 60) :
    (Fintype.card (C × Triangle k) : ℤ) -
      Fintype.card ((rewired (k := k) A).Edge) + Fintype.card (OrbitFace (map (k := k) A)) = 2 := by
  classical
  have lengths (f : OrbitFace (map (k := k) A)) :
      (orbitFaceDarts (map (k := k) A) f).card = 5 ∨
        (orbitFaceDarts (map (k := k) A) f).card = 6 := by
    obtain ⟨d, rfl⟩ := exists_dartOrbitFace_eq (map (k := k) A) f
    rw [orbitFaceDarts_dartOrbitFace_eq_faceOrbit]
    exact short_faces_of_coarse A short d
  have curvature : (∑ f : OrbitFace (map (k := k) A),
      (6 - ((orbitFaceDarts (map (k := k) A) f).card : ℤ))) = 12 := by
    calc
      _ = ∑ f : OrbitFace (map (k := k) A),
          if (orbitFaceDarts (map (k := k) A) f).card = 5 then (1 : ℤ) else 0 := by
        apply Finset.sum_congr rfl
        intro f hf
        rcases lengths f with h | h <;> simp [h]
      _ = ((pentagons (k := k) A).card : ℤ) := by simp [pentagons]
      _ = 12 := by rw [twelve_pentagons A count]; norm_num
  have faces : (∑ f : OrbitFace (map (k := k) A),
      ((orbitFaceDarts (map (k := k) A) f).card : ℤ)) = Fintype.card (map (k := k) A).D := by
    exact_mod_cast sum_card_orbitFaceDarts_eq_card_darts (map (k := k) A)
  have vertices := (map (k := k) A).card_darts_eq_three_times_card_vertices
    (TriangularRefinementConnectivity.isCubic A)
  have edges := (map (k := k) A).card_darts_eq_twice_card_edges
  simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul] at curvature
  rw [faces] at curvature
  have vertices' : (Fintype.card (map (k := k) A).D : ℤ) =
      3 * Fintype.card (C × Triangle k) := by exact_mod_cast vertices
  have edges' : (Fintype.card (map (k := k) A).D : ℤ) =
      2 * Fintype.card ((rewired (k := k) A).Edge) := by exact_mod_cast edges
  linarith

end
end FourColor.RefinementCurvatureFiveSix
