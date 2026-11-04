import MettapediaFourColor.TriangularRefinementCorridorIndependence

/-!
# Disjoint matched coarse edges supply joint refined corridors

An ordinary matching of coarse edges gives arbitrarily long independent
corridors after refinement. Independence follows from the joint geometric
readings, including where different selected triangles share boundaries.
-/

namespace FourColor.TriangularRefinementCoordinates

open Mettapedia.GraphTheory.FourColor GoertzelV24FaceDualConnectedness

noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {C V I : Type} [Fintype C] [DecidableEq C] [DecidableEq V]
  {A : TriangularRefinement.Coarse C} (L : Labels (V := V) A)
  (cell : I → C)

def matchedEnds (q : I × Fin 2) : V := L.vertex (cell q.1,q.2.castSucc)

theorem matching_away (matching : Function.Injective (matchedEnds L cell))
    {i j : I} (different : j ≠ i) (s : Fin 2) :
    L.vertex (cell j,s.castSucc) ≠ L.vertex (cell i,0) ∧
      L.vertex (cell j,s.castSucc) ≠ L.vertex (cell i,1) := by
  constructor
  · intro same
    have pairs : (j,s) = (i,0) := matching same
    exact different (congrArg Prod.fst pairs)
  · intro same
    have pairs : (j,s) = (i,1) := matching same
    exact different (congrArg Prod.fst pairs)

variable (m : ℕ) [NeZero m]
  (large : 2 ≤ m)
  (distinct : ∀ i, Function.Injective (fun s => L.vertex (cell i,s)))
  (matching : Function.Injective (matchedEnds L cell))
  (two : GoertzelV24OrbitFaceTwoSided.OrbitFacesTwoSided
    (TriangularRefinement.map (k := 3*m) A))

include large distinct matching two

theorem matched_centres_injective :
    Function.Injective (fun p : I × (Fin m × Bool) =>
      corridorCentre (A := A) m (cell p.1) p.2.1 p.2.2) := by
  rintro ⟨i,u⟩ ⟨j,v⟩ same
  by_cases eq : i = j
  · subst j
    exact Prod.ext rfl (corridor_centres_injective m L (cell i) (distinct i) same)
  · exact False.elim ((corridors_separated m L large two (cell i) (cell j) (distinct i)
      (matching_away L cell matching (Ne.symm eq)) u.1 v.1 u.2 v.2).1 same)

theorem matched_centres_independent (p q : I × (Fin m × Bool)) :
    ¬ (rotationPrimalGraph (CubicDualGeometry.dual
      (TriangularRefinement.map (k := 3*m) A) two)).Adj
        (corridorCentre (A := A) m (cell p.1) p.2.1 p.2.2)
        (corridorCentre (A := A) m (cell q.1) q.2.1 q.2.2) := by
  by_cases eq : p.1 = q.1
  · rw [eq]
    exact corridor_centres_independent m L (cell q.1) (distinct q.1) two _ _ _ _
  · exact (corridors_separated m L large two (cell p.1) (cell q.1) (distinct p.1)
      (matching_away L cell matching (Ne.symm eq)) p.2.1 q.2.1 p.2.2 q.2.2).2

end
end FourColor.TriangularRefinementCoordinates
