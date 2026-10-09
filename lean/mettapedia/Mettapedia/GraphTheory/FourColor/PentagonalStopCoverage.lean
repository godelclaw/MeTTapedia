import Mettapedia.GraphTheory.FourColor.PentagonalCollarClosing
import Mettapedia.GraphTheory.FourColor.ThreeStepCutReduction

/-!
# A geometric reduction-or-pentagonal-join branch

An actual ordered cut supplies its first row. Its facial observations either
construct the existing strict two-row reduction, with universal colouring
reconstruction, or supply the exact adjacent collision at a pentagonal stop.
The latter outcome is retained as a geometric obligation, not credited as a
reduction. Supply of a raw cut in an arbitrary map is also separate.
-/

namespace Mettapedia.GraphTheory.FourColor.ThreeStepCutRow.Cut

open GoertzelV24OpenTangleComposition ZigzagRing PhysicalForkCodeFaces
open GoertzelV24TwoEdgeCutMinimality
open GoertzelV24OpenTangleComposition.OpenTangleData

noncomputable section
universe u
attribute [local instance] Classical.propDecidable

variable {V E : Type u} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  {RS : RotationSystem.{u,u,u} V E} {k : ℕ} [NeZero k] {inner : V → Prop}
  (C : Cut RS k inner) (hC : Cubic3 RS)
  (short : ∀ d : RS.D, (RS.faceOrbit d).card = 5 ∨ (RS.faceOrbit d).card = 6)
  (ambient : BridgelessSphericalCubicMapData RS)

/-- The decision retains the original pentagonal dart and its joined star,
or the actual smaller map and a lift of every permitted colouring. -/
theorem reduction_or_pentagonal_join (hk : 3 ≤ k) :
    (∃ i : Fin k, (RS.faceOrbit (C.dart (.inr (.inr i)))).card = 5 ∧
      RS.rho ((C.row hC short).collarMiddle i) =
        (C.row hC short).collarInput (i + 1) ∧
      ¬ Function.Injective (C.row hC short).collarVertex) ∨
    ∃ hex : ∀ i : Fin k, (RS.faceOrbit (C.dart (.inr (.inr i)))).card = 6,
      Fintype.card V =
        Fintype.card {v : V // (C.twoRows hC short hex).outsideKeep v} + 4*k ∧
      Fintype.card {v : V // (C.twoRows hC short hex).outsideKeep v} <
        Fintype.card V ∧
      BridgelessSphericalCubicMapData (C.smaller hC short hex ambient) ∧
      ∀ c : (C.smaller hC short hex ambient).EdgeColoring Color,
        (C.smaller hC short hex ambient).IsTaitEdgeColoring c →
        ∃ result : RS.EdgeColoring Color, RS.IsTaitEdgeColoring result ∧
          ∀ d, result (RS.edgeOf ((C.twoRows hC short hex).exteriorDart
            (boundaryReindexDartEquiv (C.twoRows hC short hex).outsideBoundaryEquiv d))) =
            c ((C.smaller hC short hex ambient).edgeOf d) := by
  by_cases hex : ∀ i : Fin k, (RS.faceOrbit (C.dart (.inr (.inr i)))).card = 6
  · obtain ⟨hsmall, hclass, _⟩ := C.reduction hC short hex ambient hk
    exact Or.inr ⟨hex, C.vertex_loss hC short hex, hsmall, hclass,
      C.reconstruct hC short hex ambient hk⟩
  · obtain ⟨i, hi⟩ := not_forall.mp hex
    have hp : (RS.faceOrbit (C.dart (.inr (.inr i)))).card = 5 :=
      (short _).resolve_right hi
    let S := C.row hC short
    have hS : S.RotationCompatible := C.row_rotation hC short
    exact Or.inl ⟨i, hp, S.pentagonal_collar_join hS i hp,
      S.pentagonal_collar_not_injective hS ⟨i, hp⟩⟩

end
end Mettapedia.GraphTheory.FourColor.ThreeStepCutRow.Cut
