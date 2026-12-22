import MettapediaFourColor.EulerianTwoStarReduction
import MettapediaFourColor.EulerianFourStarReconstruction
import MettapediaFourColor.EulerianFourStarSupply

/-!
# Three-colouring intrinsically Eulerian spherical triangulations

Euler supplies a two- or four-valent vertex. Spherical separation supplies
a legal fold in the four-valent case. Each operation preserves the native
geometric domain, strictly decreases its actual dart count, and reconstructs
from every complete smaller three-colouring. The induction assumes neither
a reduction history nor a favourable boundary colouring.

This formalizes the classical Golovina--Yaglom reduction described in
section 2 of Tsai and West, *A new proof of 3-colorability of Eulerian
triangulations*. The complete Four Colour theorem and configuration
certificates are not used.
-/

namespace FourColor.EulerianColouring

open Mettapedia.GraphTheory.FourColor
open GoertzelV24FaceDualConnectedness
open EulerianSphere

noncomputable section
attribute [local instance] Classical.propDecidable

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]

/-- The known Eulerian triangulation theorem, obtained by intrinsic native
reductions and induction on the actual number of darts. -/
theorem three_colourable (R : RotationSystem V E) (geometry : Geometry R)
    (even : EvenDegrees R) : (rotationPrimalGraph R).Colorable 3 := by
  generalize size : Fintype.card R.D = n
  induction n using Nat.strong_induction_on generalizing V E with
  | _ n ih =>
    by_cases base : Fintype.card V ≤ 3
    · exact SimpleGraph.Colorable.mono base (rotationPrimalGraph R).colorable_of_fintype
    · have nonbase : 3 < Fintype.card V := by omega
      rcases ordered_supply R geometry even with ⟨v,two⟩ | ⟨minimumFour,v,four⟩
      · obtain ⟨d,source⟩ := vertex_surjective R geometry v
        have two' : degree R (R.vertOf d) = 2 := by rwa [source]
        let S := EulerianTwoStar.reduced R d geometry two' nonbase
        have smaller : Fintype.card S.D < n := by
          rw [← size]
          exact EulerianTwoStar.strict_darts R d geometry two' nonbase
        have colour := ih (Fintype.card S.D) smaller S
          (EulerianTwoStar.sphere_reduced R d geometry two' nonbase)
          (EulerianTwoStar.even_reduced R d geometry two' nonbase even) rfl
        obtain ⟨C,_⟩ := EulerianTwoStar.reconstruct R d geometry two' nonbase colour.some
        exact ⟨C⟩
      · have minimum : ∀ v, 3 ≤ degree R v := fun v => le_trans (by decide) (minimumFour v)
        obtain ⟨d,source⟩ := vertex_surjective R geometry v
        have four' : degree R (R.vertOf d) = 4 := by rwa [source]
        obtain ⟨x,_,degree,legal⟩ := EulerianFourStarSupply.supplied_fold R d geometry four' minimum
        let S := EulerianFourStar.reduced R x geometry degree minimum legal
        have smaller : Fintype.card S.D < n := by
          have count := EulerianFourStar.reduced_dart_count R x geometry degree minimum legal
          change Fintype.card S.D + 12 = Fintype.card R.D at count
          omega
        have colour := ih (Fintype.card S.D) smaller S
          (EulerianFourStar.sphere_reduced R x geometry degree minimum legal)
          (EulerianFourStar.even_reduced R x geometry degree minimum legal even) rfl
        obtain ⟨C,_⟩ :=
          EulerianFourStar.reconstruct R x geometry degree minimum legal even colour.some
        exact ⟨C⟩

theorem four_colourable (R : RotationSystem V E) (geometry : Geometry R)
    (even : EvenDegrees R) : (rotationPrimalGraph R).Colorable 4 :=
  SimpleGraph.Colorable.mono (by decide) (three_colourable R geometry even)

end
end FourColor.EulerianColouring
