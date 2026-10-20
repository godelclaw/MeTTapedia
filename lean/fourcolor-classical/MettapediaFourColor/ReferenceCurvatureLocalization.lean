import MettapediaFourColor.CurvatureSixStarSupply
import MettapediaFourColor.ReferenceSixStarSupply

/-!
# Curvature bounds in the actual reference minimal-counterexample graph

The counted vertices are native quotient faces, not the original cubic
vertices or darts. Their minimum degree five and signed Euler curvature
are derived from reference minimality and the exact facial-dual geometry.
The existing six-star exclusion then gives a size bound in terms of their
actual high-degree count and total negative curvature.

The smaller map is supplied by full planar minimality; no preservation of
the degree profile or negative-curvature budget under contraction is used.
-/

namespace FourColor.ReferenceCurvatureLocalization

open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open GoertzelV24FaceOrbitIncidence ReferenceEvenWheelExclusion

noncomputable section
attribute [local instance] Classical.propDecidable
local instance (A : Type*) : DecidableEq A := Classical.typeDecidableEq A
local instance {W : Type*} (H : SimpleGraph W) : DecidableRel H.Adj := Classical.decRel _
set_option backward.isDefEq.respectTransparency false

attribute [-instance]
  GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype

local instance {W : Type*} [Finite W] (H : SimpleGraph W) (v : W) :
    Fintype (H.neighborSet v) := Fintype.ofFinite _

variable {D : Type} [Fintype D] [DecidableEq D]
  (G : Hypermap D) (minimal : G.MinimalCounterExample) (point : D)

abbrev high := CurvatureSixStarSupply.high (dualGraph G minimal point)

abbrev highCount := CurvatureSixStarSupply.highCount (dualGraph G minimal point)

abbrev negativeCurvature := CurvatureSixStarSupply.negativeCurvature (dualGraph G minimal point)

/-- This lower bound is supplied by the actual ambient minimality, not
added as a new assumption on the reference counterexample. -/
theorem minimum_degree (v : OrbitFace (original G minimal point).toRotationSystem) :
    5 ≤ (dualGraph G minimal point).degree v :=
  EvenWheelHatPaths.minimum_degree (original G minimal point) (native G minimal point) v

theorem fives_eq :
    (CurvatureSixStarSupply.fives (dualGraph G minimal point)).card =
      12 + negativeCurvature G minimal point :=
  CurvatureSixStarSupply.fives_eq_of_curvature _ (minimum_degree G minimal point)
    (ReferenceSixStarSupply.curvature G minimal point)

theorem budget_eq :
    (∑ v ∈ SixStarCounting.defects (dualGraph G minimal point),
      ((dualGraph G minimal point).degree v + 1)) =
      72 + 7 * (negativeCurvature G minimal point + highCount G minimal point) :=
  CurvatureSixStarSupply.budget_eq_of_curvature _ (minimum_degree G minimal point)
    (ReferenceSixStarSupply.curvature G minimal point)

/-- Exceeding the exact budget would supply an actual all-six star. Its
empty-pair native wheel contradicts full reference dart minimality. -/
theorem size_bound :
    Fintype.card (OrbitFace (original G minimal point).toRotationSystem) ≤
      72 + 7 * (negativeCurvature G minimal point + highCount G minimal point) := by
  by_contra large
  have star := CurvatureSixStarSupply.supply_of_curvature (dualGraph G minimal point)
    (minimum_degree G minimal point) (ReferenceSixStarSupply.curvature G minimal point)
    (Nat.lt_of_not_ge large)
  exact ReferenceSixStarSupply.no_all_six_star G minimal point star

theorem coarse_size_bound :
    Fintype.card (OrbitFace (original G minimal point).toRotationSystem) ≤
      72 + 14 * negativeCurvature G minimal point :=
  (size_bound G minimal point).trans (CurvatureSixStarSupply.exact_bound_le_coarse _)

theorem size_bounds :
    Fintype.card (OrbitFace (original G minimal point).toRotationSystem) ≤
        72 + 7 * (negativeCurvature G minimal point + highCount G minimal point) ∧
      72 + 7 * (negativeCurvature G minimal point + highCount G minimal point) ≤
        72 + 14 * negativeCurvature G minimal point :=
  ⟨size_bound G minimal point, CurvatureSixStarSupply.exact_bound_le_coarse _⟩

/-- Natural subtraction gives zero for a graph smaller than seventy-two.
The signed version below states the same necessary inequality in integers. -/
theorem necessary_curvature :
    Fintype.card (OrbitFace (original G minimal point).toRotationSystem) - 72 ≤
      14 * negativeCurvature G minimal point := by
  have bound := coarse_size_bound G minimal point
  omega

theorem necessary_signed_curvature :
    (Fintype.card (OrbitFace (original G minimal point).toRotationSystem) : ℤ) - 72 ≤
      14 * (negativeCurvature G minimal point : ℤ) := by
  have bound := coarse_size_bound G minimal point
  omega

theorem at_most_seventy_two_of_zero (zero : negativeCurvature G minimal point = 0) :
    Fintype.card (OrbitFace (original G minimal point).toRotationSystem) ≤ 72 := by
  have bound := coarse_size_bound G minimal point
  rw [zero] at bound
  simpa using bound

/-- One degree-seven vertex and all other degrees five or six give exactly
one unit of negative curvature. The statement names the actual dual vertex. -/
theorem curvature_of_one_seven
    (v : OrbitFace (original G minimal point).toRotationSystem)
    (seven : (dualGraph G minimal point).degree v = 7)
    (others : ∀ w, w ≠ v → (dualGraph G minimal point).degree w = 5 ∨
      (dualGraph G minimal point).degree w = 6) :
    negativeCurvature G minimal point = 1 ∧ highCount G minimal point = 1 := by
  classical
  have only : high G minimal point = {v} := by
    ext w
    simp only [high, CurvatureSixStarSupply.high, Finset.mem_filter,
      Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · intro large
      by_contra distinct
      rcases others w distinct with five | six <;> omega
    · intro same
      subst w
      omega
  constructor
  · change (∑ w ∈ high G minimal point, ((dualGraph G minimal point).degree w - 6)) = 1
    rw [only]
    simp [seven]
  · change (high G minimal point).card = 1
    rw [only]
    simp

theorem at_most_eighty_six_of_one_seven
    (v : OrbitFace (original G minimal point).toRotationSystem)
    (seven : (dualGraph G minimal point).degree v = 7)
    (others : ∀ w, w ≠ v → (dualGraph G minimal point).degree w = 5 ∨
      (dualGraph G minimal point).degree w = 6) :
    Fintype.card (OrbitFace (original G minimal point).toRotationSystem) ≤ 86 := by
  have value := curvature_of_one_seven G minimal point v seven others
  have bound := size_bound G minimal point
  rw [value.1, value.2] at bound
  exact bound

end
end FourColor.ReferenceCurvatureLocalization
