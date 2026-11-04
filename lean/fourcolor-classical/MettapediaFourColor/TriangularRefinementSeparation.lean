import MettapediaFourColor.TriangularRefinementLabels
import MettapediaFourColor.CubicDualGeometry

/-!
# Geometric separation by coarse barycentric mass

For any chosen set of coarse vertices, its total barycentric mass changes
by at most one along a fine edge. This supplies a uniform way to prove
different corridors disjoint, without enumerating fine neighbourhoods.
-/

namespace FourColor.TriangularRefinementCoordinates

open Mettapedia.GraphTheory.FourColor
open TriangularCellSubdivision TriangularRefinementFaces
open GoertzelV24FaceOrbitIncidence GoertzelV24FaceDualConnectedness

noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {C V W : Type} {A : TriangularRefinement.Coarse C}

def Labels.map (L : Labels (V := V) A) (f : V → W) : Labels (V := W) A where
  vertex q := f (L.vertex q)
  mate_start q := congrArg f (L.mate_start q)

variable [Fintype C] [DecidableEq C] {k : ℕ} [NeZero k]

theorem bool_reading_turn_bound (L : Labels (V := Bool) A)
    (d : TriangularRefinement.Dart C k) :
    reading L ((TriangularRefinement.map (k := k) A).rho d) true ≤ reading L d true + 1 ∧
      reading L d true ≤ reading L ((TriangularRefinement.map (k := k) A).rho d) true + 1 := by
  rcases d with ⟨c,⟨⟨⟨b,i,j⟩,bound⟩,s⟩⟩
  cases a : L.vertex (c,0) <;> cases e : L.vertex (c,1) <;>
    cases f : L.vertex (c,2) <;> cases b <;> fin_cases s
  all_goals have small := bound
  all_goals dsimp only at small
  all_goals norm_num at small
  all_goals simp [reading,localReading,point,TriangularRefinement.map_rho,weight,a,e,f]
  all_goals omega

/-- The potential is defined on actual fine vertices, not chosen charts. -/
def potential (L : Labels (V := V) A) (select : V → Bool)
    (v : OrbitFace (TriangularRefinement.map (k := k) A)) : ℕ :=
  faceReading (L.map select) v true

theorem potential_edge_bound (L : Labels (V := V) A) (select : V → Bool)
    (d : TriangularRefinement.Dart C k) :
    potential L select (dartOrbitFace (TriangularRefinement.map (k := k) A) d) ≤
      potential L select (dartOrbitFace (TriangularRefinement.map (k := k) A)
        ((TriangularRefinement.map (k := k) A).alpha d)) + 1 ∧
    potential L select (dartOrbitFace (TriangularRefinement.map (k := k) A)
        ((TriangularRefinement.map (k := k) A).alpha d)) ≤
      potential L select (dartOrbitFace (TriangularRefinement.map (k := k) A) d) + 1 := by
  rw [dartOrbitFace_alpha_eq_dartOrbitFace_rho]
  exact (bool_reading_turn_bound (L.map select) d).symm

theorem potential_adjacent_bound (L : Labels (V := V) A) (select : V → Bool)
    (two : GoertzelV24OrbitFaceTwoSided.OrbitFacesTwoSided
      (TriangularRefinement.map (k := k) A))
    {u v : OrbitFace (TriangularRefinement.map (k := k) A)}
    (adjacent : (rotationPrimalGraph (CubicDualGeometry.dual
      (TriangularRefinement.map (k := k) A) two)).Adj u v) :
    potential L select u ≤ potential L select v + 1 ∧
      potential L select v ≤ potential L select u + 1 := by
  obtain ⟨d,rfl,rfl⟩ := adjacent
  exact potential_edge_bound L select d

theorem separated_of_potential_gap (L : Labels (V := V) A) (select : V → Bool)
    (two : GoertzelV24OrbitFaceTwoSided.OrbitFacesTwoSided
      (TriangularRefinement.map (k := k) A))
    {u v : OrbitFace (TriangularRefinement.map (k := k) A)}
    (gap : potential L select v + 1 < potential L select u) :
    u ≠ v ∧ ¬ (rotationPrimalGraph (CubicDualGeometry.dual
      (TriangularRefinement.map (k := k) A) two)).Adj u v := by
  constructor
  · intro same
    rw [same] at gap
    omega
  · intro adjacent
    have bound := (potential_adjacent_bound L select two adjacent).1
    omega

end
end FourColor.TriangularRefinementCoordinates
