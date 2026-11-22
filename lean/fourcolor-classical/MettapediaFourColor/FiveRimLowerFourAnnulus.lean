import MettapediaFourColor.NativeAnnulusLowerFour
import MettapediaFourColor.FiveRimAnnulus

/-!
# Actual all-five rims with degree-four outer vertices

An independently chordless hub rim supplies the outside annular corners.
Every nonhub degree between four and six suffices to recognize their
outer vertices injectively. A degree-four exterior exception is permitted;
the degree-three pinched case is not included.
-/
namespace FourColor.FiveRimLowerFourAnnulus

open SimpleGraph Equiv Equiv.Perm Mettapedia.GraphTheory.FourColor
open SimpleGraphDartRotation ExceptionalCoreOrientation ExceptionalOverlap
open PuncturedStarReturns (rim)
open EvenWheelBoundaryReading (Index)
open Fin.NatCast Fin.CommRing

noncomputable section
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false
attribute [-instance]
  GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  (rotation : Data G) (d : G.Dart) {n : ℕ}
  (cyclic : rotation.IsVertexwiseCyclic) (arity : G.degree d.fst = n + 5)
  (tri : Triangular rotation)
  (five : ∀ i : Index n, G.degree (rim rotation d i) = 5)
  (chordless : ∀ i j : Index n, G.Adj (rim rotation d i) (rim rotation d j) →
    j = i - 1 ∨ j = i + 1)

local notation "B" => FiveRimAnnulus.boundary rotation d cyclic arity tri

omit [DecidableEq V] in
include five chordless in
theorem boundary_ne_rim (i j : Index n) : B i ≠ rim rotation d j := by
  intro same
  have adjacent : G.Adj (rim rotation d i) (rim rotation d j) := by
    rw [← same]
    exact (FiveRimAnnulus.last_corner rotation d cyclic arity tri five i).1
  rcases chordless i j adjacent with previous | next
  · have clash := FiveRimAnnulus.positions_injective rotation d cyclic arity tri five i
      (a₁ := 4) (a₂ := 2) (same.trans (by
        change rim rotation d j = (FiveRimAnnulus.turn rotation d cyclic arity tri i 2).snd
        rw [previous,FiveRimAnnulus.two]))
    exact (by decide : (4 : Fin 5) ≠ 2) clash
  · have clash := FiveRimAnnulus.positions_injective rotation d cyclic arity tri five i
      (a₁ := 4) (a₂ := 0) (same.trans (by
        change rim rotation d j = (FiveRimAnnulus.turn rotation d cyclic arity tri i 0).snd
        rw [next,FiveRimAnnulus.zero]))
    exact (by decide : (4 : Fin 5) ≠ 0) clash

variable (sphere : SphericalSixStarSupply.Sphere G rotation)
  (lower : ∀ v, v ≠ d.fst → 4 ≤ G.degree v)
  (upper : ∀ v, v ≠ d.fst → G.degree v ≤ 6)

include five chordless sphere lower upper in
theorem boundary_injective : Function.Injective B := by
  have reversed : Function.Injective (FiveRimAnnulus.reverseBoundary rotation d cyclic arity tri)
      := by
    apply AnnularFacePassages.lower_four_injective rotation
      (FiveRimAnnulus.reverseRim rotation d)
      (FiveRimAnnulus.reverseBoundary rotation d cyclic arity tri)
      (FiveRimAnnulus.cells rotation d cyclic arity tri five)
    · intro i j same
      exact neg_injective (EvenWheelBoundaryReading.petal_injective rotation d cyclic arity same)
    · intro i j
      exact boundary_ne_rim rotation d cyclic arity tri five chordless (-i - 1) (-j)
    · exact sphere
    · intro i
      convert lower _
        (FiveRimAnnulus.boundary_ne_hub rotation d cyclic arity tri five (-i - 1)) using 1
      exact G.degree_instance_independent _ _ _
    · intro i
      convert upper _
        (FiveRimAnnulus.boundary_ne_hub rotation d cyclic arity tri five (-i - 1)) using 1
      exact G.degree_instance_independent _ _ _
  intro i j same
  have indices := reversed (a₁ := -i - 1) (a₂ := -j - 1) (by
    have first : -(-i - 1) - 1 = i := by abel
    have second : -(-j - 1) - 1 = j := by abel
    simpa only [FiveRimAnnulus.reverseBoundary,first,second] using same)
  calc
    i = -(-i - 1) - 1 := by abel
    _ = -(-j - 1) - 1 := congrArg (fun k : Index n => -k - 1) indices
    _ = j := by abel

end
end FourColor.FiveRimLowerFourAnnulus
