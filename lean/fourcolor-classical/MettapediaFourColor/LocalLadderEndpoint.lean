import MettapediaFourColor.LocalThreeMatchings
import MettapediaFourColor.LocalLadderSphere
import MettapediaFourColor.LocalLadderRepair

/-! One ball cannot start. Two radius-two balls and at most six edited edges suffice. -/
namespace FourColor.Augment.Local.Ladder
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option synthInstance.maxSize 4096
attribute [local instance] Classical.propDecidable
variable {k : ℕ}

open GoertzelV24TwoEdgeCutMinimality SimpleGraphDartRotation

theorem solution (k : ℕ) :
    ∃ C : (graph k).EdgeColoring Color, IsTaitEdgeColoring (graph k) C := by
  apply colour_of_three (inkGraph k) (fun u => (painted k u).toPairingChange)
  rintro x _ ⟨i,rfl⟩
  exact ⟨paint x i,i,rfl,rfl⟩

theorem separation (k : ℕ) :
    BridgelessSphericalCubicMapData (data k).toRotationSystem ∧
    (CyclicallyFiveEdgeConnected (graph k) ∧
      ∀ cut : ExactSizedCyclicEdgeCut (graph k) 5,
        (exactCutVertexSide cut).card ≤ 5 ∨ (exactCutVertexSide cut.compl).card ≤ 5) ∧
    (∃ C : (graph k).EdgeColoring Color, IsTaitEdgeColoring (graph k) C) ∧
    0 < value (origin k) ∧
    (∀ v, Walk (Radius (graph k) k) (origin k) v → v.val.1 = start k) ∧
    (∀ s v, Buffered (Radius (graph k) k) s (origin k) v → 0 < value v) ∧
    ∃ z, value z = 0 ∧ Walk (Twin (graph k)) (origin k) z := by
  exact ⟨spherical k,six k,solution k,repair k⟩

end
end FourColor.Augment.Local.Ladder
