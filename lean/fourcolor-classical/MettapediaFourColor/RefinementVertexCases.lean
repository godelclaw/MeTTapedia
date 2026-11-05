import MettapediaFourColor.TriangularRefinementInteriorSites

/-!
# Exhaustive geometric locations of a refined vertex

Every actual vertex lies at a coarse boundary point or at an interior
point of one triangular cell. The classification follows native facial
steps; it is independent of colours, parity choices and the cell count.
-/
namespace FourColor.TriangularRefinementCoordinates
open Mettapedia.GraphTheory.FourColor
open TriangularCellSubdivision TriangularRefinementFaces GoertzelV24FaceOrbitIncidence
noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {C : Type} [Fintype C] [DecidableEq C]
  (A : TriangularRefinement.Coarse C) {k : ℕ} [NeZero k]
  (P : OrbitFace (TriangularRefinement.map (k := k) A) → Prop)
  (boundary : ∀ c s t, P (dartOrbitFace (TriangularRefinement.map A) (c,boundaryDart s t)))
  (inside : ∀ c i j (bound : i+j+1 < k), 0 < i →
    P (dartOrbitFace (TriangularRefinement.map A) (c,(down k i j bound,2))))

include boundary inside

theorem down_case (c : C) (i j : ℕ) (bound : i+j+1 < k) (s : Fin 3) :
    P (dartOrbitFace (TriangularRefinement.map A) (c,(down k i j bound,s))) := by
  have via (d : TriangularRefinement.Dart C k) :
      P (dartOrbitFace (TriangularRefinement.map A) ((TriangularRefinement.map A).phi d)) →
      P (dartOrbitFace (TriangularRefinement.map A) d) := by
    rw [dartOrbitFace_phi_eq]
    exact id
  fin_cases s
  · change P (dartOrbitFace (TriangularRefinement.map A) (c,(down k i j bound,0)))
    apply via
    rw [phi_down_zero]
    by_cases positive : 0 < j
    · apply via
      rw [phi_up_zero A _ _ _ _ positive]
      exact inside c (i+1) (j-1) (by omega) (by omega)
    · have zero : j = 0 := by omega
      subst j
      have same : (up k (i+1) 0 (by omega),(0 : Fin 3)) = boundaryDart 0 (⟨i+1,by omega⟩ : Fin k) := by simp
      rw [same]
      exact boundary c 0 _
  · change P (dartOrbitFace (TriangularRefinement.map A) (c,(down k i j bound,1)))
    apply via
    rw [phi_down_one]
    by_cases far : i+j+2 < k
    · apply via
      rw [phi_up_one A _ _ _ _ (by omega)]
      apply via
      rw [phi_down_zero]
      apply via
      rw [phi_up_zero A _ _ _ _ (by omega)]
      simpa only [Nat.add_sub_cancel] using inside c (i+1) j (by omega) (by omega)
    · have same : (up k i (j+1) (by omega),(1 : Fin 3)) =
          boundaryDart 1 (⟨j+1,by omega⟩ : Fin k) := by
        apply Prod.ext
        · apply Subtype.ext
          simp [up,boundaryDart,reverse,Fin.ext_iff]
          omega
        · rfl
      rw [same]
      exact boundary c 1 _
  · change P (dartOrbitFace (TriangularRefinement.map A) (c,(down k i j bound,2)))
    by_cases positive : 0 < i
    · exact inside c i j bound positive
    · have zero : i = 0 := by omega
      subst i
      apply via
      rw [phi_down_two]
      have same : (up k 0 j (by omega),(2 : Fin 3)) =
          boundaryDart 2 (⟨k-1-j,by omega⟩ : Fin k) := by
        apply Prod.ext
        · apply Subtype.ext
          simp [up,boundaryDart,reverse,Fin.ext_iff]
          omega
        · rfl
      rw [same]
      exact boundary c 2 _

theorem up_case (c : C) (i j : ℕ) (h : i+j < k) (s : Fin 3) :
    P (dartOrbitFace (TriangularRefinement.map A) (c,(up k i j h,s))) := by
  by_cases on : Boundary (up k i j h,s)
  · rw [← boundaryDart_segment _ on]
    exact boundary c s _
  · fin_cases s
    · change P (dartOrbitFace (TriangularRefinement.map A) (c,(up k i j h,0)))
      have positive : 0 < j := by simp [Boundary,up] at on; omega
      rw [← dartOrbitFace_phi_eq,phi_up_zero A c i j h positive]
      exact down_case A P boundary inside c _ _ _ 2
    · change P (dartOrbitFace (TriangularRefinement.map A) (c,(up k i j h,1)))
      have far : i+j+1 < k := by simp [Boundary,up] at on; omega
      rw [← dartOrbitFace_phi_eq,phi_up_one A c i j h far]
      exact down_case A P boundary inside c _ _ _ 0
    · change P (dartOrbitFace (TriangularRefinement.map A) (c,(up k i j h,2)))
      have positive : 0 < i := by simp [Boundary,up] at on; omega
      rw [← dartOrbitFace_phi_eq,phi_up_two A c i j h positive]
      exact down_case A P boundary inside c _ _ _ 1

/-- The two location cases cover every fine vertex, including all seams. -/
theorem all_vertices : ∀ v, P v := by
  intro v
  obtain ⟨⟨c,d⟩,rfl⟩ := exists_dartOrbitFace_eq (TriangularRefinement.map (k := k) A) v
  rcases d with ⟨⟨⟨b,i,j⟩,bound⟩,s⟩
  cases b
  · have small : i.val+j.val < k := by simpa using bound
    exact up_case A P boundary inside c i.val j.val small s
  · have small : i.val+j.val+1 < k := by simpa using bound
    exact down_case A P boundary inside c i.val j.val small s

end
end FourColor.TriangularRefinementCoordinates
