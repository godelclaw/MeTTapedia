import Mettapedia.GraphTheory.FourColor.TriangularRefinementConnectivity
import Mettapedia.GraphTheory.FourColor.TriangularRefinementFaceLengths

/-!
# Curvature retained by literal triangular refinement

When every coarse face is pentagonal, the fine pentagonal darts are
exactly the retained coarse corners. Counting their facial fibres gives
the pentagon count without enumerating fine hexagons. Together with the
dart partitions this derives the Euler equation for a twenty-cell source.
No colouring, reduction history or spherical-map hypothesis is used.
-/

namespace Mettapedia.GraphTheory.FourColor.TriangularRefinementCurvature

open TriangularRefinement TriangularCellSubdivision TriangularRefinementFaces
open TriangularRefinementFaceLengths GoertzelV24FaceOrbitIncidence

noncomputable section
set_option backward.isDefEq.respectTransparency false
variable {C : Type} [Fintype C] [DecidableEq C]
variable (A : Coarse C) {k : ℕ} [NeZero k]

theorem up_interior_six (c : C) (i j : ℕ) (h : i+j < k) (s : Fin 3)
    (interior : ¬ Boundary (up k i j h,s)) :
    ((map (k := k) A).faceOrbit (c,(up k i j h,s))).card = 6 := by
  fin_cases s
  · change ((map (k := k) A).faceOrbit (c,(up k i j h,0))).card = 6
    have positive : 0 < j := by simp [Boundary,up] at interior; omega
    rw [← face_card_phi A,phi_up_zero A c i j h positive]
    exact down_six A c i (j-1) _ 2
  · change ((map (k := k) A).faceOrbit (c,(up k i j h,1))).card = 6
    have bound : i+j+1 < k := by simp [Boundary,up] at interior; omega
    rw [← face_card_phi A,phi_up_one A c i j h bound]
    exact down_six A c i j bound 0
  · change ((map (k := k) A).faceOrbit (c,(up k i j h,2))).card = 6
    have positive : 0 < i := by simp [Boundary,up] at interior; omega
    rw [← face_card_phi A,phi_up_two A c i j h positive]
    exact down_six A c (i-1) j _ 1

theorem five_iff_corner (coarse_five : ∀ q, (coarseFace A q).card = 5)
    (d : TriangularRefinement.Dart C k) :
    ((map (k := k) A).faceOrbit d).card = 5 ↔ ∃ q, corner q = d := by
  constructor
  · rcases d with ⟨c,⟨⟨⟨b,i,j⟩,bound⟩,s⟩⟩
    cases b
    · have h : i.val+j.val < k := by simpa using bound
      change ((map (k := k) A).faceOrbit (c,(up k i.val j.val h,s))).card = 5 → _
      intro five
      by_cases hb : Boundary (up k i.val j.val h,s)
      · let t := segment (up k i.val j.val h,s)
        have eq : boundaryDart s t = (up k i.val j.val h,s) :=
          boundaryDart_segment _ hb
        by_cases hz : t.val = 0
        · have zero : t = 0 := Fin.ext (by simpa using hz)
          refine ⟨(c,s),?_⟩
          change (c,boundaryDart s 0) = _
          rw [← zero,eq]
          rfl
        · have six := boundary_six A c s t (by omega)
          rw [eq,five] at six
          omega
      · have six := up_interior_six A c i.val j.val h s hb
        omega
    · have h : i.val+j.val+1 < k := by simpa using bound
      change ((map (k := k) A).faceOrbit (c,(down k i.val j.val h,s))).card = 5 → _
      intro five
      have six := down_six A c i.val j.val h s
      omega
  · rintro ⟨q,rfl⟩
    rw [corner_card]
    exact coarse_five q

def fiveDarts : Finset (TriangularRefinement.Dart C k) :=
  Finset.univ.filter fun d => ((map (k := k) A).faceOrbit d).card = 5

def pentagons : Finset (OrbitFace (map (k := k) A)) :=
  Finset.univ.filter fun f => (orbitFaceDarts (map (k := k) A) f).card = 5

theorem fiveDarts_corner_image (coarse_five : ∀ q, (coarseFace A q).card = 5) :
    fiveDarts (k := k) A = Finset.univ.image (corner (C := C) (k := k)) := by
  classical
  ext d
  simp only [fiveDarts,Finset.mem_filter,Finset.mem_univ,true_and,
    Finset.mem_image]
  exact (five_iff_corner A coarse_five d).trans (by simp)

theorem fiveDarts_card (coarse_five : ∀ q, (coarseFace A q).card = 5) :
    (fiveDarts (k := k) A).card = 3 * Fintype.card C := by
  classical
  rw [fiveDarts_corner_image A coarse_five,
    Finset.card_image_of_injective _ (corner_injective (C := C) (k := k))]
  simp [Fintype.card_prod,Nat.mul_comm]

theorem pentagons_fibre_count :
    (fiveDarts (k := k) A).card = 5 * (pentagons (k := k) A).card := by
  classical
  have maps : (↑(fiveDarts (k := k) A) : Set (TriangularRefinement.Dart C k)).MapsTo
      (dartOrbitFace (map (k := k) A)) (↑(pentagons (k := k) A) : Set (OrbitFace (map (k := k) A))) := by
    intro d hd
    simp only [pentagons,Finset.mem_coe,Finset.mem_filter,Finset.mem_univ,true_and]
    rw [orbitFaceDarts_dartOrbitFace_eq_faceOrbit]
    exact (Finset.mem_filter.mp hd).2
  rw [Finset.card_eq_sum_card_fiberwise
    (f := dartOrbitFace (map (k := k) A))
    (s := fiveDarts (k := k) A) (t := pentagons (k := k) A) maps]
  have fibre (f : OrbitFace (map (k := k) A)) (hf : f ∈ pentagons (k := k) A) :
      {d ∈ fiveDarts (k := k) A | dartOrbitFace (map (k := k) A) d = f} =
        orbitFaceDarts (map (k := k) A) f := by
    have five : (orbitFaceDarts (map (k := k) A) f).card = 5 := (Finset.mem_filter.mp hf).2
    ext d
    simp only [Finset.mem_filter,mem_orbitFaceDarts_iff]
    constructor
    · exact fun h => h.2
    · intro eq
      refine ⟨?_,eq⟩
      simp only [fiveDarts,Finset.mem_filter,Finset.mem_univ,true_and]
      rw [← orbitFaceDarts_dartOrbitFace_eq_faceOrbit,eq]
      exact five
  calc
    ∑ f ∈ pentagons (k := k) A, ({d ∈ fiveDarts (k := k) A | dartOrbitFace (map (k := k) A) d = f}).card
        = ∑ f ∈ pentagons (k := k) A, 5 := by
          apply Finset.sum_congr rfl
          intro f hf
          rw [fibre f hf]
          exact (Finset.mem_filter.mp hf).2
    _ = 5 * (pentagons (k := k) A).card := by simp [Nat.mul_comm]

theorem pentagons_twelve (coarse_five : ∀ q, (coarseFace A q).card = 5)
    (twenty : Fintype.card C = 20) : (pentagons (k := k) A).card = 12 := by
  have count := fiveDarts_card (k := k) A coarse_five
  rw [pentagons_fibre_count,twenty] at count
  omega

theorem euler (coarse_five : ∀ q, (coarseFace A q).card = 5)
    (twenty : Fintype.card C = 20) :
    (Fintype.card (C × Triangle k) : ℤ) -
      Fintype.card ((rewired (k := k) A).Edge) + Fintype.card (OrbitFace (map (k := k) A)) = 2 := by
  classical
  have lengths (f : OrbitFace (map (k := k) A)) :
      (orbitFaceDarts (map (k := k) A) f).card = 5 ∨
        (orbitFaceDarts (map (k := k) A) f).card = 6 := by
    obtain ⟨d,rfl⟩ := exists_dartOrbitFace_eq (map (k := k) A) f
    rw [orbitFaceDarts_dartOrbitFace_eq_faceOrbit]
    exact short_faces_of_coarse A (fun q => Or.inl (coarse_five q)) d
  have curvature : (∑ f : OrbitFace (map (k := k) A),
      (6 - ((orbitFaceDarts (map (k := k) A) f).card : ℤ))) = 12 := by
    calc
      _ = ∑ f : OrbitFace (map (k := k) A),
          if (orbitFaceDarts (map (k := k) A) f).card = 5 then (1 : ℤ) else 0 := by
        apply Finset.sum_congr rfl
        intro f hf
        rcases lengths f with h | h <;> simp [h]
      _ = ((pentagons (k := k) A).card : ℤ) := by simp [pentagons]
      _ = 12 := by rw [pentagons_twelve A coarse_five twenty]; norm_num
  have faces : (∑ f : OrbitFace (map (k := k) A),
      ((orbitFaceDarts (map (k := k) A) f).card : ℤ)) = Fintype.card (map (k := k) A).D := by
    exact_mod_cast sum_card_orbitFaceDarts_eq_card_darts (map (k := k) A)
  have vertices := (map (k := k) A).card_darts_eq_three_times_card_vertices
    (TriangularRefinementConnectivity.isCubic A)
  have edges := (map (k := k) A).card_darts_eq_twice_card_edges
  simp only [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,
    nsmul_eq_mul] at curvature
  rw [faces] at curvature
  have vertices' : (Fintype.card (map (k := k) A).D : ℤ) =
      3 * Fintype.card (C × Triangle k) := by exact_mod_cast vertices
  have edges' : (Fintype.card (map (k := k) A).D : ℤ) =
      2 * Fintype.card ((rewired (k := k) A).Edge) := by exact_mod_cast edges
  linarith

end
end Mettapedia.GraphTheory.FourColor.TriangularRefinementCurvature
