import Mettapedia.GraphTheory.FourColor.L0WiredCapPolicy
import Mettapedia.GraphTheory.FourColor.CubicStarKempeParity

/-! # The local parity obligations for a selected cap region

Actual proper star colourings supply saturation through the common parity
law. Every selection also respects the four literal seam identities.
-/
namespace Mettapedia.GraphTheory.FourColor.L0WiredCapPolicy
open L0WiredCapFinite CubicStarKempeParity

def ParitySafe (s : Profile) (j : Fin 5) : Prop :=
  (∀ i : Obs, selection s j i = true → active (movePair s) (observation s i)) ∧
  (∀ v : Fin 7, EvenSelection (fun i => selection s j ((star v i).castAdd 7))) ∧
  ∀ k : Fin 4, selection s j (seamKnown k) = selection s j (seamOutside k)
  deriving Decidable

end Mettapedia.GraphTheory.FourColor.L0WiredCapPolicy
