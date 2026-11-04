import MettapediaFourColor.NativeCoarseTriangulation
import MettapediaFourColor.EulerianDartDeletion
import MettapediaFourColor.RefinementCurvatureFiveSix

/-!
# Coarse corner orbits retain the original vertices and degrees

The chart equivalence conjugates the coarse corner permutation to the
original vertex rotation. Consequently it preserves whole vertex fibres
and their cardinalities, rather than only a parity summary.
-/

namespace FourColor.NativeTriangularCharts

open Mettapedia.GraphTheory.FourColor
open GoertzelV24FaceOrbitIncidence EulerianSphere Equiv Equiv.Perm
open TriangularRefinementFaces TriangularRefinementFaceLengths

noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  (R : RotationSystem V E) (geometry : Geometry R)
  (root : OrbitFace R → R.D) (root_face : ∀ f, dartOrbitFace R (root f) = f)

theorem coarse_phi_pow (q : OrbitFace R × Fin 3) (n : ℕ) :
    chart R geometry root root_face
        ((coarsePhi (coarse R geometry root root_face) ^ n) q) =
      (R.rho ^ n) (chart R geometry root root_face q) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [pow_succ', Perm.mul_apply]
    rw [coarse_phi, ih]

theorem coarse_sameCycle (q p : OrbitFace R × Fin 3) :
    (coarsePhi (coarse R geometry root root_face)).SameCycle q p ↔
      R.rho.SameCycle (chart R geometry root root_face q)
        (chart R geometry root root_face p) := by
  constructor
  · intro same
    obtain ⟨n, eq⟩ := same.exists_nat_pow_eq
    have actual := coarse_phi_pow R geometry root root_face q n
    rw [eq] at actual
    rw [actual]
    exact (SameCycle.refl _ _).pow_right
  · intro same
    obtain ⟨n, eq⟩ := same.exists_nat_pow_eq
    have actual : (coarsePhi (coarse R geometry root root_face) ^ n) q = p := by
      apply (chart R geometry root root_face).injective
      rw [coarse_phi_pow, eq]
    rw [← actual]
    exact (SameCycle.refl _ _).pow_right

theorem coarse_same_vertex (q p : OrbitFace R × Fin 3) :
    (coarsePhi (coarse R geometry root root_face)).SameCycle q p ↔
      R.vertOf (chart R geometry root root_face q) =
        R.vertOf (chart R geometry root root_face p) := by
  rw [coarse_sameCycle]
  constructor
  · intro same
    obtain ⟨n, eq⟩ := same.exists_nat_pow_eq
    rw [← eq, EulerianDartDeletion.vertex_pow]
  · exact geometry.cyclic _ _

theorem coarse_face_image (q : OrbitFace R × Fin 3) :
    (coarseFace (coarse R geometry root root_face) q).image
        (chart R geometry root root_face) =
      R.dartsAt (R.vertOf (chart R geometry root root_face q)) := by
  classical
  ext d
  obtain ⟨p, rfl⟩ := (chart R geometry root root_face).surjective d
  rw [Finset.mem_image]
  simp only [RotationSystem.dartsAt, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨x, member, same⟩
    have xp := (chart R geometry root root_face).injective same
    subst x
    exact ((coarse_same_vertex R geometry root root_face q p).mp
      ((mem_coarseFace _ _ _).mp member)).symm
  · intro same
    exact ⟨p, (mem_coarseFace _ _ _).mpr
      ((coarse_same_vertex R geometry root root_face q p).mpr same.symm), rfl⟩

theorem coarse_face_card (q : OrbitFace R × Fin 3) :
    (coarseFace (coarse R geometry root root_face) q).card =
      degree R (R.vertOf (chart R geometry root root_face q)) := by
  classical
  rw [← Finset.card_image_of_injective _ (chart R geometry root root_face).injective,
    coarse_face_image]
  rfl

include geometry

theorem five_vertices_twelve
    (short : ∀ v, degree R v = 5 ∨ degree R v = 6) :
    (Finset.univ.filter fun v => degree R v = 5).card = 12 := by
  classical
  have balance := curvature R geometry
  have terms (v : V) : (6 - (degree R v : ℤ)) =
      if degree R v = 5 then (1 : ℤ) else 0 := by
    rcases short v with h | h <;> simp [h]
  simp_rw [terms] at balance
  have count : ((Finset.univ.filter fun v => degree R v = 5).card : ℤ) = 12 := by
    simpa using balance
  exact_mod_cast count

theorem five_darts_sixty
    (short : ∀ v, degree R v = 5 ∨ degree R v = 6) :
    (Finset.univ.filter fun d : R.D => degree R (R.vertOf d) = 5).card = 60 := by
  classical
  let S := Finset.univ.filter fun d : R.D => degree R (R.vertOf d) = 5
  have fibre (v : V) : {d ∈ S | R.vertOf d = v} =
      if degree R v = 5 then R.dartsAt v else ∅ := by
    ext d
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases h : degree R v = 5
    · simp only [h, ite_true, RotationSystem.dartsAt,
        Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun p => p.2, fun p => ⟨p ▸ h, p⟩⟩
    · simp only [h, ite_false, Finset.notMem_empty, iff_false, not_and]
      intro hd same
      exact h (same ▸ hd)
  have count := Finset.card_eq_sum_card_fiberwise (f := R.vertOf)
    (s := S) (t := Finset.univ) (by simp)
  have fibre_count (v : V) : ({d ∈ S | R.vertOf d = v}).card =
      if degree R v = 5 then 5 else 0 := by
    rw [fibre]
    by_cases h : degree R v = 5
    · simp only [h, ite_true]
      exact h
    · simp [h]
  simp_rw [fibre_count] at count
  have twelve := five_vertices_twelve R geometry short
  change S.card = 60
  rw [count]
  simp [← Finset.sum_filter, twelve]

theorem coarse_five_darts_sixty
    (short : ∀ v, degree R v = 5 ∨ degree R v = 6) :
    (RefinementCurvatureFiveSix.coarseFiveDarts
      (coarse R geometry root root_face)).card = 60 := by
  classical
  have image : (RefinementCurvatureFiveSix.coarseFiveDarts
      (coarse R geometry root root_face)).image (chart R geometry root root_face) =
      Finset.univ.filter (fun d : R.D => degree R (R.vertOf d) = 5) := by
    ext d
    obtain ⟨q, rfl⟩ := (chart R geometry root root_face).surjective d
    simp only [Finset.mem_image, RefinementCurvatureFiveSix.coarseFiveDarts,
      Finset.mem_filter, Finset.mem_univ, true_and, coarse_face_card]
    constructor
    · rintro ⟨p, hp, eq⟩
      simpa only [eq] using hp
    · intro h
      exact ⟨q, h, rfl⟩
  rw [← Finset.card_image_of_injective _ (chart R geometry root root_face).injective,
    image]
  exact five_darts_sixty R geometry short

end
end FourColor.NativeTriangularCharts
